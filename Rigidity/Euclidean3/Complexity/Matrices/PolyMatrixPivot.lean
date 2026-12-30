import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixPivotFind

/-! Search a rectangular matrix for a nonzero pivot in row-major order.
When the rectangle is zero, both indices equal their respective dimensions. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def marker (w : Word) (i j : ℕ) : Word := if entry w i j = 0 then [] else [true]

def rowMask (w : Word) (i : ℕ) : Word := enumerate (cols w) (marker w i)

def pivotRow (w : Word) : ℕ := firstMarked (rowMask w) (rows w)

def pivotCol (w : Word) : ℕ := firstMarked (marker w (pivotRow w)) (cols w)

theorem marker_empty (w : Word) (i j : ℕ) : marker w i j = [] ↔ entry w i j = 0 := by
  unfold marker
  split <;> simp_all

theorem rowMask_empty (w : Word) (i : ℕ) :
    rowMask w i = [] ↔ ∀ j, j < cols w → entry w i j = 0 := by
  simp only [rowMask,enumerate,List.flatMap_eq_nil_iff,List.mem_range,marker_empty]

theorem pivotRow_le (w : Word) : pivotRow w ≤ rows w := firstMarked_le _ _

theorem pivotCol_le (w : Word) : pivotCol w ≤ cols w := firstMarked_le _ _

theorem pivot_spec (w : Word)
    (h : ∃ i < rows w, ∃ j < cols w, entry w i j ≠ 0) :
    pivotRow w < rows w ∧ pivotCol w < cols w ∧ entry w (pivotRow w) (pivotCol w) ≠ 0 := by
  obtain ⟨i,hi,j,hj,ne⟩ := h
  have ri : pivotRow w < rows w :=
    firstMarked_lt _ _ ⟨i,hi,fun e => ne ((rowMask_empty _ _).mp e j hj)⟩
  have hit : rowMask w (pivotRow w) ≠ [] := firstMarked_hit _ _ ri
  have cj : pivotCol w < cols w := by
    apply lt_of_le_of_ne (pivotCol_le w)
    intro eq
    have e := (firstMarked_end (marker w (pivotRow w)) (cols w)).mp eq
    exact hit ((rowMask_empty w _).mpr fun t ht => (marker_empty _ _ _).mp (e _ ht))
  exact ⟨ri,cj,fun z => firstMarked_hit _ _ cj ((marker_empty _ _ _).mpr z)⟩

theorem pivot_none (w : Word)
    (h : ¬ ∃ i < rows w, ∃ j < cols w, entry w i j ≠ 0) :
    pivotRow w = rows w ∧ pivotCol w = cols w := by
  have ri : pivotRow w = rows w := by
    apply (firstMarked_end _ _).mpr
    intro i hi
    apply (rowMask_empty _ _).mpr
    exact fun j hj => Classical.byContradiction fun ne => h ⟨i,hi,j,hj,ne⟩
  refine ⟨ri,(firstMarked_end _ _).mpr ?_⟩
  intro j _
  apply (marker_empty _ _ _).mpr
  rw [ri]
  simp [entry,trim]

theorem pivot_zero (w : Word) (h : ∀ i < rows w, ∀ j < cols w, entry w i j = 0) :
    pivotRow w = rows w ∧ pivotCol w = cols w := by
  apply pivot_none
  rintro ⟨i,hi,j,hj,ne⟩
  exact ne (h _ hi _ hj)

theorem pivotRow_lt_iff (w : Word) : pivotRow w < rows w ↔
    ∃ i < rows w, ∃ j < cols w, entry w i j ≠ 0 := by
  refine ⟨fun lt => ?_,fun h => (pivot_spec w h).1⟩
  by_contra h
  exact lt.ne (pivot_none w h).1

variable {u : Args m → Word} {i j : Args m → ℕ}

theorem Computes.marker (hu : Computes u) (hi : ComputesNat i) (hj : ComputesNat j) :
    Computes (fun x => Poly.marker (u x) (i x) (j x)) :=
  (hu.entry hi hj).ifZero (Poly.const []) (Poly.const [true])

theorem Computes.rowMask (hu : Computes u) (hi : ComputesNat i) :
    Computes (fun x => Poly.rowMask (u x) (i x)) := by
  unfold Poly.rowMask
  apply hu.cols.enumerate
  exact hu.weaken.marker hi.weaken (proj 0).natLength

theorem Computes.pivotRow (hu : Computes u) : ComputesNat (fun x => Poly.pivotRow (u x)) := by
  unfold Poly.pivotRow
  apply hu.rows.firstMarked
  exact hu.weaken.rowMask (proj 0).natLength

theorem Computes.pivotCol (hu : Computes u) : ComputesNat (fun x => Poly.pivotCol (u x)) := by
  unfold Poly.pivotCol
  apply hu.cols.firstMarked
  exact hu.weaken.marker hu.pivotRow.weaken (proj 0).natLength

end Rigidity.E3.Poly
