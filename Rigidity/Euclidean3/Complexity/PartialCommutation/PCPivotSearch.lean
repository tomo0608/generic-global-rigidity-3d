import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPivotSearchRows

/-! An ordered search for a nonsingular full minor. One pass selects
rows and a second pass selects columns of the retained submatrix.
Both passes use exactly one rational rank query per distinct index. -/
noncomputable section
open Matrix Finset Module
namespace Rigidity.E3.PC
namespace PivotSearch

lemma square_det {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (h : A.rank = r) : A.det ≠ 0 := by
  have dim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,h,Module.finrank_pi,Fintype.card_fin] at dim
  have ker := Submodule.finrank_eq_zero.mp
    (show finrank ℚ (LinearMap.ker A.mulVecLin) = 0 by omega)
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  exact LinearMap.ker_eq_bot.mp ker

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
  (A : Matrix ι κ ℚ) (rows : List ι) (cols : List κ)

/-- The selected row and column sets and the two rank-query traces. -/
def search : (Finset ι × Trace ι) × (Finset κ × Trace κ) :=
  let u := select A rows
  (u,select (cut A u.1)ᵀ cols)

omit [Fintype ι] in
theorem query_lengths :
    (search A rows cols).1.2.length = rows.dedup.length ∧
    (search A rows cols).2.2.length = cols.dedup.length :=
  ⟨scan_length _ _ _,scan_length _ _ _⟩

omit [Fintype ι] in
theorem query_scores :
    (∀ q ∈ (search A rows cols).1.2, q.2 = score A q.1) ∧
    (∀ q ∈ (search A rows cols).2.2,
      q.2 = score (cut A (search A rows cols).1.1)ᵀ q.1) :=
  ⟨scan_scores _ _ _,scan_scores _ _ _⟩

variable (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols)
include hr hc

theorem rank_tests :
    (search A rows cols).1.2.length + (search A rows cols).2.2.length =
      Fintype.card ι + Fintype.card κ := by
  obtain ⟨a,b⟩ := query_lengths A rows cols
  rw [a,b,dedup_length rows hr,dedup_length cols hc]

theorem search_spec :
    let U := (search A rows cols).1.1
    let V := (search A rows cols).2.1
    U.card = A.rank ∧ V.card = A.rank ∧
      (A.submatrix (Subtype.val : U → ι) (Subtype.val : V → κ)).rank = A.rank := by
  obtain ⟨s,h⟩ := select_spec A rows hr
  obtain ⟨t,g⟩ := select_spec (cut A (select A rows).1)ᵀ cols hc
  rw [rank_transpose,h] at t g
  refine ⟨s,t,?_⟩
  rw [← Matrix.rank_transpose (A.submatrix _ _)]
  exact g

def rowOrder : PivotRows A ≃ ι :=
  complete rows hr (search A rows cols).1.1 (search_spec A rows cols hr hc).1

def colOrder : PivotCols A ≃ κ :=
  complete cols hc (search A rows cols).2.1 (search_spec A rows cols hr hc).2.1

theorem minor_nonsingular :
    (A.submatrix (rowOrder A rows cols hr hc) (colOrder A rows cols hr hc)).toBlocks₁₁.det ≠ 0 := by
  obtain ⟨s,t,h⟩ := search_spec A rows cols hr hc
  let U := (search A rows cols).1.1
  let V := (search A rows cols).2.1
  let B := A.submatrix (Subtype.val : U → ι) (Subtype.val : V → κ)
  let e := leadingOrder rows hr U s
  let f := leadingOrder cols hc V t
  have eq : (A.submatrix (rowOrder A rows cols hr hc) (colOrder A rows cols hr hc)).toBlocks₁₁ =
      B.submatrix e f := by
    ext i j
    rfl
  rw [eq]
  apply square_det
  rw [Matrix.rank_submatrix]
  exact h

end PivotSearch

/-- Explicit pivoting with supplied row and column orders. The rank
oracle is mathematical matrix rank, and the index search uses no
choice of a minor or of a complement. -/
def pivotSearch {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (rows : List ι) (cols : List κ)
    (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols) : Pivot A :=
  let found := PivotSearch.search A rows cols
  let spec := PivotSearch.search_spec A rows cols hr hc
  let p := PivotSearch.complete rows hr found.1.1 spec.1
  let q := PivotSearch.complete cols hc found.2.1 spec.2.1
  pivotOfMinor A p q (PivotSearch.minor_nonsingular A rows cols hr hc)

end Rigidity.E3.PC
