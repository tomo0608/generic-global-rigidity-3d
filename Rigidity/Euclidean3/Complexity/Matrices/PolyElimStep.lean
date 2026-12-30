import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrix
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


def pivotAt (w : Word) (i j : ℕ) : Word :=
  encodeMatrix (rows w) (cols w) (pivotUpdate (entry w) i j)

theorem Computes.pivotAt {i j : Args m → ℕ}
    (hw : Computes u) (hi : ComputesNat i) (hj : ComputesNat j) :
    Computes (fun x => Poly.pivotAt (u x) (i x) (j x)) := by
  have h : ComputesMatrix (fun x => Poly.rows (u x)) (fun x => Poly.cols (u x))
      (fun x => pivotUpdate (Poly.entry (u x)) (i x) (j x)) :=
    ComputesMatrix.ofEntries hw.rows hw.cols (hw.weaken.weaken.pivotEntry
      hi.weaken.weaken hj.weaken.weaken (proj _).natLength (proj _).natLength)
  exact h.bits

def normalizedMatrix (w : Word) := encodeMatrix (rows w) (cols w) (entry w)

theorem normalizedMatrix_eq (w : Word) :
    normalizedMatrix w = encodeFinMatrix (decodeFinMatrix (rows w) (cols w) w) := by
  rw [normalizedMatrix,decodeFinMatrix,encodeFinMatrix,ofMatrix_toMatrix]
  exact encodeMatrix_congr fun i hi j hj => (if_pos ⟨hi,hj⟩).symm

def tally (n : ℕ) (A : Matrix (Fin r) (Fin c) ℚ) := joinWords (unary n) (encodeFinMatrix A)

def startRank (w : Word) := joinWords [] (normalizedMatrix w)

theorem startRank_eq (w : Word) :
    startRank w = tally 0 (decodeFinMatrix (rows w) (cols w) w) := by
  rw [startRank,normalizedMatrix_eq]
  rfl

theorem Computes.startRank (hw : Computes u) :
    Computes (fun x => Poly.startRank (u x)) := (const []).joinWords hw.matrix.bits

def countPivot (s : Word) (i j : ℕ) : Word :=
  let w := rightWord s
  if entry w i j = 0 then s else joinWords (true :: leftWord s) (pivotAt w i j)

theorem Computes.countPivot {i j : Args m → ℕ}
    (hs : Computes u) (hi : ComputesNat i) (hj : ComputesNat j) :
    Computes (fun x => Poly.countPivot (u x) (i x) (j x)) :=
  (hs.rightWord.entry hi hj).ifZero hs
    ((hs.leftWord.prefix true).joinWords (hs.rightWord.pivotAt hi hj))

end Rigidity.E3.Poly
