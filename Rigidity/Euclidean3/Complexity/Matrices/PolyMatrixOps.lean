import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixMul

/-! Pointwise arithmetic, transpose, and one elimination step. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}
variable {r c : Args m → ℕ} {A B : Args m → Table}

namespace ComputesMatrix

theorem zipWith (ha : ComputesMatrix r c A) (hb : ComputesMatrix r c B)
    (op : ℚ → ℚ → ℚ)
    (h : ∀ {u v : Args (m+2) → ℚ}, ComputesRat u → ComputesRat v →
      ComputesRat (fun x => op (u x) (v x))) :
    ComputesMatrix r c (fun x i j => op (A x i j) (B x i j)) := by
  have ht : ComputesMatrix r c (fun x i j =>
      op (trim (r x) (c x) (A x) i j) (trim (r x) (c x) (B x) i j)) :=
    ofEntries ha.rows ha.cols
      (h (ha.weaken.weaken.entry (proj _).natLength (proj _).natLength)
        (hb.weaken.weaken.entry (proj _).natLength (proj _).natLength))
  apply ht.congr
  intro x i hi j hj
  simp [trim,hi,hj]

theorem add (ha : ComputesMatrix r c A) (hb : ComputesMatrix r c B) :
    ComputesMatrix r c (fun x i j => A x i j + B x i j) :=
  ha.zipWith hb (· + ·) (fun hu hv => hu.add hv)

theorem sub (ha : ComputesMatrix r c A) (hb : ComputesMatrix r c B) :
    ComputesMatrix r c (fun x i j => A x i j - B x i j) :=
  ha.zipWith hb (· - ·) (fun hu hv => hu.sub hv)

theorem transpose (ha : ComputesMatrix r c A) :
    ComputesMatrix c r (fun x j i => A x i j) := by
  have ht : ComputesMatrix c r (fun x j i => trim (r x) (c x) (A x) i j) :=
    ofEntries ha.cols ha.rows (ha.weaken.weaken.entry (proj _).natLength (proj _).natLength)
  exact ht.congr (fun _ _ hj _ hi => if_pos ⟨hi,hj⟩)

end ComputesMatrix

def pivotUpdate (A : Table) (p q : ℕ) : Table :=
  fun i j => A i j - A i q * A p j / A p q

theorem Computes.pivotEntry {u : Args m → Word} {p q i j : Args m → ℕ}
    (hu : Computes u) (hp : ComputesNat p) (hq : ComputesNat q)
    (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => pivotUpdate (Poly.entry (u x)) (p x) (q x) (i x) (j x)) :=
  (hu.entry hi hj).sub (((hu.entry hi hq).mul (hu.entry hp hj)).div (hu.entry hp hq))

theorem ComputesMatrix.pivot {p q : Args m → ℕ} (ha : ComputesMatrix r c A)
    (hp : ComputesNat p) (hq : ComputesNat q) (vp : ∀ x, p x < r x) (vq : ∀ x, q x < c x) :
    ComputesMatrix r c (fun x => pivotUpdate (A x) (p x) (q x)) := by
  have ht : ComputesMatrix r c (fun x => pivotUpdate
      (Poly.entry (encodeMatrix (r x) (c x) (A x))) (p x) (q x)) :=
    ofEntries ha.rows ha.cols (ha.bits.weaken.weaken.pivotEntry
      hp.weaken.weaken hq.weaken.weaken (proj _).natLength (proj _).natLength)
  apply ht.congr
  intro x i hi j hj
  simp [entry_encode,pivotUpdate,trim,hi,hj,vp x,vq x]

end Rigidity.E3.Poly
