import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPivotSearchList

/-! Greedy selection of an independent spanning set of rational rows.
The same procedure applied to a transpose then selects columns. -/
noncomputable section
open Matrix Finset Module
namespace Rigidity.E3.PC.PivotSearch
variable {ι κ : Type} [DecidableEq ι] [Fintype κ] (A : Matrix ι κ ℚ)

def cut (T : Finset ι) : Matrix T κ ℚ := A.submatrix Subtype.val id

def score (T : Finset ι) := (cut A T).rank

def space (T : Finset ι) := Submodule.span ℚ (Set.range (cut A T).row)

omit [DecidableEq ι] [Fintype κ] in
lemma row_mem {i : ι} {T : Finset ι} (h : i ∈ T) : A.row i ∈ space A T :=
  Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

omit [DecidableEq ι] [Fintype κ] in
lemma space_mono {U V : Finset ι} (sub : U ⊆ V) : space A U ≤ space A V := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,sub i.property⟩,rfl⟩

omit [DecidableEq ι] in
lemma score_eq (T : Finset ι) : score A T = finrank ℚ (space A T) :=
  rank_eq_finrank_span_row _

omit [DecidableEq ι] in
lemma score_le (T : Finset ι) : score A T ≤ T.card := by
  simpa using (cut A T).rank_le_card_height

lemma step (T : Finset ι) (ind : score A T = T.card) (i : ι) :
    let next := if T.card < score A (insert i T) then insert i T else T
    score A next = next.card ∧ space A (insert i T) ≤ space A next := by
  dsimp only
  have mono := space_mono A (subset_insert i T)
  split
  · have a := card_insert_le i T
    have b := score_le A (insert i T)
    exact ⟨by omega,le_rfl⟩
  next h =>
    refine ⟨ind,(Submodule.eq_of_le_of_finrank_eq mono ?_).ge⟩
    refine le_antisymm (Submodule.finrank_mono mono) ?_
    rw [← score_eq,← score_eq,ind]
    exact not_lt.mp h

lemma scan_spec (T : Finset ι) (ind : score A T = T.card) (l : List ι) :
    let U := (scan (score A) T l).1
    score A U = U.card ∧ space A T ≤ space A U ∧ ∀ i ∈ l, A.row i ∈ space A U := by
  induction l generalizing T with
  | nil => exact ⟨ind,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨a,b⟩ := step A T ind i
    obtain ⟨c,e,g⟩ := ih _ a
    have span := b.trans e
    refine ⟨c,(space_mono A (subset_insert i T)).trans span,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact span (row_mem A (mem_insert_self _ _))
    exact g j m

def select (l : List ι) := scan (score A) ∅ l.dedup

theorem select_spec [Fintype ι] (l : List ι) (all : ∀ i, i ∈ l) :
    (select A l).1.card = A.rank ∧ (cut A (select A l).1).rank = A.rank := by
  have empty : score A ∅ = (∅ : Finset ι).card := Nat.eq_zero_of_le_zero (score_le A _)
  obtain ⟨a,_,h⟩ := scan_spec A ∅ empty l.dedup
  have eq : space A (select A l).1 = Submodule.span ℚ (Set.range A.row) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i (List.mem_dedup.mpr (all i))
  have k : score A (select A l).1 = A.rank := by
    rw [score_eq,eq,rank_eq_finrank_span_row]
  exact ⟨a.symm.trans k,k⟩

end Rigidity.E3.PC.PivotSearch
