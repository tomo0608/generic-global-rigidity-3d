import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPivotBlock

/-! Normalization of an arbitrary rectangular rational matrix.
The transformations are explicit once the row and column orderings
of a nonsingular full minor are supplied. -/
noncomputable section
open Matrix
namespace Rigidity.E3.PC
variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev PivotRows (A : Matrix ι κ ℚ) := Fin A.rank ⊕ Fin (Fintype.card ι - A.rank)

abbrev PivotCols (A : Matrix ι κ ℚ) := Fin A.rank ⊕ Fin (Fintype.card κ - A.rank)

namespace PivotBlock
variable {μ ν : Type} [Fintype μ] [Fintype ν]

lemma reindex_normal (A : Matrix ι κ ℚ) (p : μ ≃ ι) (q : ν ≃ κ)
    (L : Matrix μ μ ℚ) (R : Matrix ν ν ℚ) :
    L.submatrix id p.symm * A * R.submatrix q.symm id = L * A.submatrix p q * R := by
  have eq : (A.submatrix p q).submatrix p.symm q.symm = A := by
    ext i j
    simp
  calc
    _ = L.submatrix id p.symm * (A.submatrix p q).submatrix p.symm q.symm *
        R.submatrix q.symm id := by rw [eq]
    _ = _ := by rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]

lemma reindex_right [DecidableEq μ] (p : μ ≃ ι)
    (L R : Matrix μ μ ℚ) (h : L * R = 1) :
    L.submatrix id p.symm * R.submatrix p.symm id = 1 := by
  rw [submatrix_mul_equiv,submatrix_id_id,h]

omit [Fintype ι] in
lemma reindex_left [DecidableEq μ] [DecidableEq ι] (p : μ ≃ ι)
    (L R : Matrix μ μ ℚ) (h : L * R = 1) :
    L.submatrix p.symm id * R.submatrix id p.symm = 1 := by
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,h,submatrix_one_equiv]

end PivotBlock

variable [DecidableEq ι] [DecidableEq κ]

structure Pivot (A : Matrix ι κ ℚ) where
  left : Matrix (PivotRows A) ι ℚ
  right : Matrix κ (PivotCols A) ℚ
  leftInv : Matrix ι (PivotRows A) ℚ
  rightInv : Matrix (PivotCols A) κ ℚ
  left_mul_inv : left * leftInv = 1
  inv_mul_left : leftInv * left = 1
  right_mul_inv : right * rightInv = 1
  inv_mul_right : rightInv * right = 1
  normal : left * A * right = fromBlocks 1 0 0 0

open PivotBlock in
def pivotOfMinor (A : Matrix ι κ ℚ) (p : PivotRows A ≃ ι) (q : PivotCols A ≃ κ)
    (h : (A.submatrix p q).toBlocks₁₁.det ≠ 0) : Pivot A where
  left := (left (A.submatrix p q)).submatrix id p.symm
  right := (right (A.submatrix p q)).submatrix q.symm id
  leftInv := (leftInv (A.submatrix p q)).submatrix p.symm id
  rightInv := (rightInv (A.submatrix p q)).submatrix id q.symm
  left_mul_inv := reindex_right p _ _ (left_mul_inv _ h)
  inv_mul_left := reindex_left p _ _ (inv_mul_left _ h)
  right_mul_inv := reindex_left q _ _ (right_mul_inv _)
  inv_mul_right := reindex_right q _ _ (inv_mul_right _)
  normal := (reindex_normal A p q _ _).trans (normal _ h (rank_submatrix A p q).le)

omit [DecidableEq ι] in
lemma completeOrder {r : ℕ} (f : Fin r → ι) (inj : Function.Injective f) :
    ∃ p : Fin r ⊕ Fin (Fintype.card ι - r) ≃ ι, ∀ i, p (.inl i) = f i := by
  classical
  let e := Equiv.ofInjective f inj
  have count : Fintype.card {x : ι // x ∉ Set.range f} = Fintype.card ι - r := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range f),
      ← Fintype.card_congr e,Fintype.card_fin]
  let g := (Fintype.equivFinOfCardEq count).symm
  exact ⟨(Equiv.sumCongr e g).trans (Equiv.Set.sumCompl (Set.range f)),fun _ => rfl⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem pivot_minor (A : Matrix ι κ ℚ) :
    ∃ (p : PivotRows A ≃ ι) (q : PivotCols A ≃ κ), (A.submatrix p q).toBlocks₁₁.det ≠ 0 := by
  obtain ⟨r,c,h⟩ := rank_minor A
  have ir : Function.Injective r := by
    intro i j e
    by_contra ne
    apply h
    exact det_zero_of_row_eq ne (funext fun l => congrArg (fun k => A k (c l)) e)
  have ic : Function.Injective c := by
    intro i j e
    by_contra ne
    apply h
    exact det_zero_of_column_eq ne (fun k => congrArg (A (r k)) e)
  obtain ⟨p,hp⟩ := completeOrder r ir
  obtain ⟨q,hq⟩ := completeOrder c ic
  refine ⟨p,q,?_⟩
  have eq : (A.submatrix p q).toBlocks₁₁ = A.submatrix r c := by
    ext i j
    change A (p (.inl i)) (q (.inl j)) = A (r i) (c j)
    rw [hp,hq]
  exact eq.symm ▸ h

/-- Normalize using the leading minor of a full-rank row/column ordering. -/
def pivot (A : Matrix ι κ ℚ) : Pivot A :=
  let row := (pivot_minor A).choose
  let col := (pivot_minor A).choose_spec.choose
  pivotOfMinor A row col (pivot_minor A).choose_spec.choose_spec

theorem pivot_exists (A : Matrix ι κ ℚ) : Nonempty (Pivot A) := ⟨pivot A⟩

end Rigidity.E3.PC
