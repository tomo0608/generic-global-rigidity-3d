import Rigidity.Euclidean3.Complexity.Matrices.PolyPivotOrder
import Rigidity.Euclidean3.Complexity.Programs.PolyTables
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPivotSearch

/-! Prefix ranks of the rational table identify the positions at which
a new independent row is available. A second pass on the transpose
restricted to the leading rows gives the column permutation. -/
open Matrix Module
namespace Rigidity.E3.Poly

def prefixRank (B : Table) (c n : ℕ) : ℕ := (elimRank (encodeMatrix n c B)).length

theorem prefixRank_eq (B : Table) (c n : ℕ) :
    prefixRank B c n = (toMatrix n c B).rank := by
  rw [prefixRank,elimRank_table,unary_length]

def orderedPivotRow (r c : ℕ) (B : Table) : ℕ → ℕ :=
  PivotOrder.order r (prefixRank B c)

def pivotTranspose (r c : ℕ) (B : Table) : Table :=
  fun j i => B (orderedPivotRow r c B i) j

def orderedPivotCol (r c : ℕ) (B : Table) : ℕ → ℕ :=
  orderedPivotRow c (prefixRank B c r) (pivotTranspose r c B)

namespace PivotOrder
variable (B : Table) (c : ℕ)

def rowAt (n : ℕ) : Fin c → ℚ := fun j => B n j.val

def space (n : ℕ) : Submodule ℚ (Fin c → ℚ) :=
  Submodule.span ℚ (Set.range (toMatrix n c B).row)

lemma dim (n : ℕ) : finrank ℚ (space B c n) = prefixRank B c n := by
  rw [prefixRank_eq,Matrix.rank_eq_finrank_span_row]
  rfl

lemma growing (n : ℕ) : space B c n ≤ space B c (n+1) := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castSucc,rfl⟩

lemma space_step (n : ℕ) :
    space B c (n+1) ≤ space B c n ⊔ Submodule.span ℚ {rowAt B c n} := by
  rw [← show Submodule.span ℚ (Set.range (toMatrix n c B).row) = space B c n from rfl,
    ← Submodule.span_union]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  by_cases h : i.val < n
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  have e : i.val = n := by omega
  exact Or.inr (show rowAt B c i.val = rowAt B c n by rw [e])

theorem prefix_stair : Stair (prefixRank B c) := by
  refine ⟨?_, fun n => ⟨?_,?_⟩⟩
  · rw [prefixRank_eq]
    exact Nat.eq_zero_of_le_zero ((toMatrix 0 c B).rank_le_card_height.trans (by simp))
  · rw [← dim,← dim]
    exact Submodule.finrank_mono (growing B c n)
  · let W := Submodule.span ℚ {rowAt B c n}
    have one : finrank ℚ W ≤ 1 := finrank_span_le_card ({rowAt B c n} : Set (Fin c → ℚ))
    have h := Submodule.finrank_sup_add_finrank_inf_eq (space B c n) W
    rw [← dim,← dim]
    exact (Submodule.finrank_mono (space_step B c n)).trans
      (((Nat.le_add_right _ _).trans_eq h).trans (Nat.add_le_add_left one _))

lemma selected_span (r n : ℕ) (hn : n ≤ r) :
    space B c n ≤ space (fun i j => B (orderedPivotRow r c B i) j) c (prefixRank B c r) := by
  induction n with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Fin.elim0 i
  | succ n ih =>
    have h := prefix_stair B c
    have prev := ih (Nat.le_of_succ_le hn)
    rcases (h.2 n).1.eq_or_lt with eq|lt
    · have same := Submodule.eq_of_le_of_finrank_eq (growing B c n) (by rw [dim,dim,eq])
      exact same ▸ prev
    apply (space_step B c n).trans
    refine sup_le prev (Submodule.span_le.mpr ?_)
    rintro _ (rfl : _ = rowAt B c n)
    have bound := lt.trans_le (h.mono hn)
    have eq : orderedPivotRow r c B (prefixRank B c n) = n := by
      rw [orderedPivotRow, order, if_pos bound]
      exact pick_step h hn lt
    apply Submodule.subset_span
    refine ⟨⟨_,bound⟩, ?_⟩
    change rowAt B c (orderedPivotRow r c B (prefixRank B c n)) = rowAt B c n
    rw [eq]

end PivotOrder

end Rigidity.E3.Poly
