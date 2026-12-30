import Rigidity.Euclidean3.Complexity.Matrices.PolyInverseStep

/-! Write the four evolving blocks as P, Q, R, S and the original input
as A. The relations A R = P = Q A and I + S A = R hold initially and
survive each update in the upper left block. -/
open Polynomial
namespace Rigidity.E3.Poly
namespace Inverse
open PC.Elimination
variable {m n : ℕ}

def upper (B : Square (n+n)) : Square n := B.submatrix (Fin.castAdd n) (Fin.natAdd n)
def lower (B : Square (n+n)) : Square n := B.submatrix (Fin.natAdd n) (Fin.castAdd n)
def last (B : Square (n+n)) : Square n := B.submatrix (Fin.natAdd n) (Fin.natAdd n)

structure Relations (A : Square n) (B : Square (n+n)) : Prop where
  ar : A * lower B = corner B
  qa : upper B * A = corner B
  sa : 1 + last B * A = lower B

lemma corner_full (n : ℕ) (A : Table) : corner (full n A) = toMatrix n n A := by
  ext i j
  change augment n A i.val j.val = A i j
  simp [augment]

lemma upper_full (n : ℕ) (A : Table) : upper (full n A) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change augment n A i.val (n+j.val) = _
  simp [augment,Fin.ext_iff]

lemma lower_full (n : ℕ) (A : Table) : lower (full n A) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change augment n A (n+i.val) j.val = _
  simp [augment,Fin.ext_iff]

lemma last_full (n : ℕ) (A : Table) : last (full n A) = 0 := by
  ext i j
  change augment n A (n+i.val) (n+j.val) = 0
  simp [augment]

theorem initial (n : ℕ) (A : Table) : Relations (toMatrix n n A) (full n A) := by
  constructor <;> simp [upper_full,lower_full,last_full,corner_full]

lemma sum_left (a b c : Fin n → ℚ) (x y : ℚ) :
    (∑ t, a t * (b t - c t * x / y)) = (∑ t, a t * b t) - (∑ t, a t * c t) * x / y := by
  rw [Finset.sum_mul,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

lemma sum_right (a b c : Fin n → ℚ) (x y : ℚ) :
    (∑ t, (a t - x * b t / y) * c t) = (∑ t, a t * c t) - x * (∑ t, b t * c t) / y := by
  rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem Relations.step {A : Square n} {B : Square (n+n)} (h : Relations A B)
    (i j : Fin n) :
    Relations A (update B (Fin.castAdd n i) (Fin.castAdd n j)) := by
  have ar (a b) := congrArg (fun M : Square n => M a b) h.ar
  have qa (a b) := congrArg (fun M : Square n => M a b) h.qa
  have sa (a b) := congrArg (fun M : Square n => M a b) h.sa
  simp only [Matrix.add_apply,Matrix.mul_apply,corner,lower,upper,last,
    Matrix.submatrix_apply] at ar qa sa
  constructor
  · ext a b
    simp only [Matrix.mul_apply,corner,lower,Matrix.submatrix_apply,PC.Elimination.update,
      Matrix.of_apply]
    rw [sum_left,ar,ar]
  · ext a b
    simp only [Matrix.mul_apply,corner,upper,Matrix.submatrix_apply,PC.Elimination.update,
      Matrix.of_apply]
    rw [sum_right,qa,qa]
  · ext a b
    simp only [Matrix.add_apply,Matrix.mul_apply,lower,last,Matrix.submatrix_apply,
      PC.Elimination.update,Matrix.of_apply]
    rw [sum_right,← add_sub_assoc,sa,qa]

end Inverse
end Rigidity.E3.Poly
