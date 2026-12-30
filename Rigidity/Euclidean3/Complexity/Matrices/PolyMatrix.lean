import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixIter

/-! Connect the uniform bit-string routines to rectangular matrices
indexed by finite ordinals, including the mathematical matrix product. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}
variable {r k c : ℕ}

def ofMatrix (M : Matrix (Fin r) (Fin c) ℚ) : Table :=
  fun i j => if hi : i < r then if hj : j < c then M ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

def toMatrix (r c : ℕ) (A : Table) : Matrix (Fin r) (Fin c) ℚ :=
  Matrix.of fun i j => A i.val j.val

def encodeFinMatrix (M : Matrix (Fin r) (Fin c) ℚ) : Word := encodeMatrix r c (ofMatrix M)

def decodeFinMatrix (r c : ℕ) (w : Word) : Matrix (Fin r) (Fin c) ℚ :=
  toMatrix r c (entry w)

@[simp] theorem ofMatrix_apply (M : Matrix (Fin r) (Fin c) ℚ) (i : Fin r) (j : Fin c) :
    ofMatrix M i j = M i j := by simp [ofMatrix]

@[simp] theorem toMatrix_ofMatrix (M : Matrix (Fin r) (Fin c) ℚ) :
    toMatrix r c (ofMatrix M) = M := by
  ext i j
  simp [toMatrix]

@[simp] theorem trim_ofMatrix (M : Matrix (Fin r) (Fin c) ℚ) : trim r c (ofMatrix M) = ofMatrix M := by
  funext i j
  by_cases hi : i < r <;> by_cases hj : j < c <;> simp [trim,ofMatrix,hi,hj]

@[simp] theorem ofMatrix_toMatrix (A : Table) : ofMatrix (toMatrix r c A) = trim r c A := by
  funext i j
  by_cases hi : i < r <;> by_cases hj : j < c <;> simp [trim,ofMatrix,toMatrix,hi,hj]

@[simp] theorem entry_encodeFinMatrix (M : Matrix (Fin r) (Fin c) ℚ) :
    entry (encodeFinMatrix M) = ofMatrix M := by
  rw [encodeFinMatrix,entry_encode,trim_ofMatrix]

@[simp] theorem decode_encodeFinMatrix (M : Matrix (Fin r) (Fin c) ℚ) :
    decodeFinMatrix r c (encodeFinMatrix M) = M := by
  rw [decodeFinMatrix,entry_encodeFinMatrix,toMatrix_ofMatrix]

theorem encodeFinMatrix_injective : Function.Injective (encodeFinMatrix (r := r) (c := c)) :=
  Function.LeftInverse.injective decode_encodeFinMatrix

theorem encodeFinMatrix_length_le {M : Matrix (Fin r) (Fin c) ℚ} {h : ℕ}
    (height : ∀ i j, ratHeight (M i j) ≤ h) :
    (encodeFinMatrix M).length ≤ r+1 + (c+1 + r*(c*(2*(3*h+3)+1))) := by
  apply encodeMatrix_length_le
  intro i hi j hj
  unfold ofMatrix
  rw [dif_pos hi,dif_pos hj]
  exact height _ _

theorem toMatrix_mul (r k c : ℕ) (A B : Table) :
    toMatrix r c (matMul k A B) = toMatrix r k A * toMatrix k c B := by
  ext i j
  rw [Matrix.mul_apply]
  exact (Fin.sum_univ_eq_sum_range (fun t => A i t * B t j) k).symm

theorem mulWords_fin (M : Matrix (Fin r) (Fin k) ℚ) (N : Matrix (Fin k) (Fin c) ℚ) :
    mulWords (encodeFinMatrix M) (encodeFinMatrix N) = encodeFinMatrix (M*N) := by
  rw [encodeFinMatrix,encodeFinMatrix,mulWords_encode,encodeFinMatrix]
  have h := toMatrix_mul r k c (ofMatrix M) (ofMatrix N)
  rw [toMatrix_ofMatrix,toMatrix_ofMatrix] at h
  rw [← h,ofMatrix_toMatrix,encodeMatrix_trim]

theorem mulWords_polytime : Computes (fun x : Args 2 => mulWords (x 0) (x 1)) :=
  (proj 0).mulWords (proj 1)

end Rigidity.E3.Poly
