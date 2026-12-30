import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixCode

/-! Uniform construction and random access at unary row and column
indices. Construction calls the coefficient routine in row-major order. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}
variable {u : Args m → Word} {r c i j : Args m → ℕ} {A B : Args m → Table}

theorem ComputesNat.header (hr : ComputesNat r) :
    Computes (fun x => Poly.header (r x)) := Computes.append hr (Poly.const [false])

theorem Computes.unmark (hu : Computes u) : Computes (fun x => Poly.unmark (u x)) := by
  apply (hu.drop (hu.dimension.header)).congr
  intro x
  simp only [Poly.unmark,header_length]

theorem Computes.rows (hu : Computes u) : ComputesNat (fun x => Poly.rows (u x)) :=
  hu.dimension

theorem Computes.cols (hu : Computes u) : ComputesNat (fun x => Poly.cols (u x)) :=
  hu.unmark.dimension

theorem Computes.entry (hu : Computes u) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => Poly.entry (u x) (i x) (j x)) := by
  have offset := (hi.mul hu.cols).add hj
  have read := (hu.unmark.unmark.skipFields offset).leftWord.decodeRat
  have zero := (ComputesRat.const (m := m) 0).bits
  apply (hi.ifLt hu.rows (hj.ifLt hu.cols read.bits zero) zero).congr
  intro x
  simp only [Poly.entry,trim]
  by_cases a : i x < Poly.rows (u x) <;> by_cases b : j x < Poly.cols (u x) <;> simp [a,b]

def ComputesMatrix (r c : Args m → ℕ) (A : Args m → Table) : Prop :=
  Computes (fun x => encodeMatrix (r x) (c x) (A x))

namespace ComputesMatrix

theorem bits (h : ComputesMatrix r c A) :
    Computes (fun x => encodeMatrix (r x) (c x) (A x)) := h

theorem ofEntries (hr : ComputesNat r) (hc : ComputesNat c)
    (h : ComputesRat (fun z : Args (m+2) =>
      A (Fin.tail (Fin.tail z)) (z (Fin.succ 0)).length (z 0).length)) :
    ComputesMatrix r c A := by
  unfold ComputesMatrix encodeMatrix
  apply hr.header.append
  apply hc.header.append
  unfold matrixBody fields
  apply hr.enumerate
  exact hc.weaken.enumerate _ h.bits.frame

theorem rows (h : ComputesMatrix r c A) : ComputesNat r := by
  simpa only [rows_encode] using h.bits.rows

theorem cols (h : ComputesMatrix r c A) : ComputesNat c := by
  simpa only [cols_encode] using h.bits.cols

theorem entry (h : ComputesMatrix r c A) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => trim (r x) (c x) (A x) (i x) (j x)) := by
  simpa only [entry_encode] using h.bits.entry hi hj

theorem get (h : ComputesMatrix r c A) (hi : ComputesNat i) (hj : ComputesNat j)
    (ri : ∀ x, i x < r x) (cj : ∀ x, j x < c x) :
    ComputesRat (fun x => A x (i x) (j x)) :=
  (h.entry hi hj).congr (fun x => if_pos ⟨ri x,cj x⟩)

theorem weaken (h : ComputesMatrix r c A) :
    ComputesMatrix (fun z : Args (m+1) => r (Fin.tail z)) (fun z => c (Fin.tail z))
      (fun z => A (Fin.tail z)) := h.bits.weaken

theorem congr (h : ComputesMatrix r c A)
    (eq : ∀ x i, i < r x → ∀ j, j < c x → A x i j = B x i j) :
    ComputesMatrix r c B :=
  h.bits.congr fun x => encodeMatrix_congr (eq x)

end ComputesMatrix

theorem Computes.matrix (hu : Computes u) :
    ComputesMatrix (fun x => Poly.rows (u x)) (fun x => Poly.cols (u x)) (fun x => Poly.entry (u x)) :=
  ComputesMatrix.ofEntries hu.rows hu.cols
    (hu.weaken.weaken.entry (proj _).natLength (proj _).natLength)

end Rigidity.E3.Poly
