import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCommon

/-! Matroid rank on the rows of an affine system. A common tensor
evaluation realizes each row rank multiplied by the same positive
integer, so ordinary subspace inequalities suffice. -/
noncomputable section
open Matrix Finset Module
open scoped Classical
namespace Rigidity.E3.PC.System

variable {ι κ α : Type} {d : Fin 3 → ℕ}
    (S : System ι κ α) {U V T : Finset ι} {i : ι}

def rows (T : Finset ι) : System T κ α where
  base := S.base.submatrix Subtype.val id
  coeff k a := (S.coeff k a).submatrix Subtype.val id

variable [Fintype α]

lemma rows_eval (T : Finset ι) (M : Point α d) :
    (S.rows T).eval M = (S.eval M).submatrix
      (fun a : T × Block.TensorIndex d => (a.1.val,a.2)) id := by
  ext
  rfl

def rowSpace (M : Point α d) (T : Finset ι) :=
  Submodule.span ℚ (Set.range ((S.rows T).eval M).row)

lemma rowSpace_mono (M : Point α d) (sub : U ⊆ V) :
    S.rowSpace M U ≤ S.rowSpace M V := by
  apply Submodule.span_mono
  rintro _ ⟨⟨a,j⟩,rfl⟩
  exact ⟨(⟨a.val,sub a.property⟩,j),rfl⟩

lemma rowSpace_union [DecidableEq ι] (M : Point α d) (U V : Finset ι) :
    S.rowSpace M (U ∪ V) = S.rowSpace M U ⊔ S.rowSpace M V := by
  apply le_antisymm _ (sup_le (S.rowSpace_mono M subset_union_left)
    (S.rowSpace_mono M subset_union_right))
  unfold rowSpace
  rw [← Submodule.span_union]
  apply Submodule.span_mono
  rintro _ ⟨⟨a,j⟩,rfl⟩
  rcases mem_union.mp a.property with m|m
  · exact .inl ⟨(⟨a.val,m⟩,j),rfl⟩
  exact .inr ⟨(⟨a.val,m⟩,j),rfl⟩

variable [Fintype κ]

def rowRank (T : Finset ι) : ℕ := (S.rows T).pcRank

lemma rowSpace_dim (M : Point α d) (T : Finset ι) :
    finrank ℚ (S.rowSpace M T) = ((S.rows T).eval M).rank :=
  (rank_eq_finrank_span_row _).symm

theorem rowRank_le_card (T : Finset ι) : S.rowRank T ≤ T.card := by
  apply (S.rows T).pcRank_le.mpr
  intro D M
  simpa [Block.volume] using ((S.rows T).eval M).rank_le_card_height

theorem rowRank_le_width (T : Finset ι) : S.rowRank T ≤ Fintype.card κ :=
  (S.rows T).pcRank_le.mpr (S.rows T).bounded_width

@[simp] theorem rowRank_empty : S.rowRank ∅ = 0 :=
  Nat.eq_zero_of_le_zero (S.rowRank_le_card _)

theorem rowRank_mono (sub : U ⊆ V) : S.rowRank U ≤ S.rowRank V := by
  apply (S.rows U).pcRank_le.mpr
  intro D M
  have h := Submodule.finrank_mono (S.rowSpace_mono M sub)
  rw [rowSpace_dim,rowSpace_dim] at h
  exact h.trans (((S.rows V).pcRank_le (r := S.rowRank V)).mp le_rfl _ _)

theorem rowRank_common (I : Finset (Finset ι)) :
    ∃ x : Input α, 0 < Block.volume x.sizes ∧ ∀ T ∈ I,
      finrank ℚ (S.rowSpace x.data T) = S.rowRank T * Block.volume x.sizes := by
  obtain ⟨x,pos,h⟩ := pcRank_common (I := fun b : I => ↥b.val) (J := fun _ => κ)
    (fun b => S.rows b.val)
  refine ⟨x,volume_pos pos,fun T ht => ?_⟩
  rw [rowSpace_dim]
  exact h ⟨T,ht⟩

section Insert
variable [DecidableEq ι]

lemma rowSpace_submod (M : Point α d) (U V : Finset ι) :
    finrank ℚ (S.rowSpace M (U ∪ V)) + finrank ℚ (S.rowSpace M (U ∩ V)) ≤
      finrank ℚ (S.rowSpace M U) + finrank ℚ (S.rowSpace M V) := by
  have le : S.rowSpace M (U ∩ V) ≤ S.rowSpace M U ⊓ S.rowSpace M V :=
    le_inf (S.rowSpace_mono M inter_subset_left) (S.rowSpace_mono M inter_subset_right)
  rw [rowSpace_union]
  exact (Nat.add_le_add_left (Submodule.finrank_mono le) _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq (S.rowSpace M U) (S.rowSpace M V)).le

theorem rowRank_submod (U V : Finset ι) :
    S.rowRank (U ∪ V) + S.rowRank (U ∩ V) ≤ S.rowRank U + S.rowRank V := by
  obtain ⟨x,pos,h⟩ := S.rowRank_common {U,V,U ∪ V,U ∩ V}
  have a := S.rowSpace_submod x.data U V
  rw [h (U ∪ V) (by simp),h (U ∩ V) (by simp),h U (by simp),h V (by simp),
    ← add_mul,← add_mul] at a
  exact Nat.le_of_mul_le_mul_right a pos

theorem rowRank_insert_le (i : ι) (T : Finset ι) :
    S.rowRank (insert i T) ≤ S.rowRank T + 1 := by
  have h := S.rowRank_submod {i} T
  rw [show ({i} : Finset _) ∪ T = insert i T by ext; simp] at h
  have a := S.rowRank_le_card {i}
  rw [card_singleton] at a
  omega

lemma rowRank_insert_eq (h : S.rowRank T < S.rowRank (insert i T)) :
    S.rowRank (insert i T) = S.rowRank T + 1 :=
  le_antisymm (S.rowRank_insert_le _ _) h

theorem rowRank_closed_mono (sub : U ⊆ V)
    (h : S.rowRank (insert i U) = S.rowRank U) : S.rowRank (insert i V) = S.rowRank V := by
  have a := S.rowRank_submod (insert i U) V
  have b := S.rowRank_mono (show U ⊆ insert i U ∩ V from subset_inter (subset_insert _ _) sub)
  have c := S.rowRank_mono (subset_insert i V)
  rw [insert_union,union_eq_right.mpr sub] at a
  omega

end Insert

@[simp] theorem rowRank_univ [Fintype ι] : S.rowRank univ = S.pcRank := by
  let e : (↥(univ : Finset ι)) ≃ ι :=
    ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  have eq (D) (M : Point α D) : ((S.rows univ).eval M).rank = (S.eval M).rank := by
    rw [rows_eval]
    exact Matrix.rank_submatrix _ (e.prodCongr (Equiv.refl _)) (Equiv.refl _)
  refine le_antisymm ((S.rows univ).pcRank_le.mpr ?_) (S.pcRank_le.mpr ?_)
  · intro D M
    rw [eq]
    exact (S.pcRank_le (r := S.pcRank)).mp le_rfl _ _
  intro D M
  rw [← eq]
  exact ((S.rows univ).pcRank_le (r := S.rowRank univ)).mp le_rfl _ _

end Rigidity.E3.PC.System
