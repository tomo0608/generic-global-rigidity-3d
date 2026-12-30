import Rigidity.Euclidean3.Complexity.Matrices.PolyMinor

/-! Polynomial heights for rational matrix powers. Multiply the entire
matrix by the common product of denominators once. The resulting integer
power grows by at most n times the maximal integer entry per factor. -/
open Finset Matrix
namespace Rigidity.E3.Poly
variable {n h : ℕ}

namespace WordMatrix

def denom (A : Matrix (Fin n) (Fin n) ℚ) : ℕ := ∏ i, Minor.rowDen A i

def integral (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((denom A / (A i j).den : ℕ) : ℤ) * (A i j).num

variable (A : Matrix (Fin n) (Fin n) ℚ)

theorem denom_pos : 0 < denom A := prod_pos fun i _ => Minor.rowDen_pos A i

theorem den_dvd (i j : Fin n) : (A i j).den ∣ denom A := by
  have first : (A i j).den ∣ Minor.rowDen A i :=
    dvd_prod_of_mem (fun k => (A i k).den) (mem_univ j)
  exact first.trans (dvd_prod_of_mem (Minor.rowDen A) (mem_univ i))

theorem integral_cast (i j : Fin n) : ((integral A i j : ℤ) : ℚ) = (denom A : ℚ) * A i j := by
  rw [integral,of_apply,Int.cast_mul,Int.cast_natCast,← Rat.den_mul_eq_num,
    ← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel (den_dvd A i j)]

theorem integral_pow_cast (t : ℕ) (i j : Fin n) :
    (((integral A)^t) i j : ℚ) = (denom A : ℚ)^t * (A^t) i j := by
  induction t generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ,pow_succ,pow_succ,Matrix.mul_apply,Int.cast_sum,Matrix.mul_apply,
      Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [Int.cast_mul,ih,integral_cast]
    ring

theorem pow_div (t : ℕ) (i j : Fin n) :
    (A^t) i j = Rat.divInt (((integral A)^t) i j) ((denom A ^ t : ℕ) : ℤ) := by
  rw [Rat.divInt_eq_div,Int.cast_natCast,Nat.cast_pow,integral_pow_cast,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (denom_pos A).ne'))]

theorem denom_bound (height : ∀ i j, ratHeight (A i j) ≤ h) : denom A ≤ 2^(h*n*n) := by
  simpa only [denom,Fintype.card_fin] using Minor.prod_den_le A height

theorem integral_bound (height : ∀ i j, ratHeight (A i j) ≤ h) (i j : Fin n) :
    (integral A i j).natAbs ≤ 2^(h*n*n+h) := by
  rw [integral,of_apply,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans (denom_bound A height))
    (Nat.size_le.mp ((le_max_left _ _).trans (height i j))).le

lemma abs_sum (f : Fin n → ℤ) : (∑ k, f k).natAbs ≤ ∑ k, (f k).natAbs := by
  rw [← Nat.cast_le (α := ℤ),Nat.cast_sum]
  simp only [Int.natCast_natAbs]
  exact Finset.abs_sum_le_sum_abs _ _

theorem int_pow_bound (Z : Matrix (Fin n) (Fin n) ℤ) (b : ℕ)
    (bound : ∀ i j, (Z i j).natAbs ≤ 2^b) (t : ℕ) (i j : Fin n) :
    ((Z^t) i j).natAbs ≤ 2^((n+b)*t) := by
  induction t generalizing i j with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ t ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply (abs_sum _).trans
    calc
      _ ≤ ∑ _ : Fin n, 2^((n+b)*t) * 2^b := by
        apply sum_le_sum
        intro k _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ih i k) (bound k j)
      _ = n * (2^((n+b)*t) * 2^b) := by simp
      _ ≤ 2^n * (2^((n+b)*t) * 2^b) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; ring

end WordMatrix

open WordMatrix in
theorem ratHeight_matrix_pow (A : Matrix (Fin n) (Fin n) ℚ)
    (height : ∀ i j, ratHeight (A i j) ≤ h) (t : ℕ) (i j : Fin n) :
    ratHeight ((A^t) i j) ≤ (n+(h*n*n+h))*t + 1 := by
  rw [pow_div A]
  apply ratHeight_divInt _ _ (Nat.succ_pos _)
  · apply Nat.size_le.mpr
    exact (int_pow_bound _ _ (integral_bound A height) t i j).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [Int.natAbs_natCast,Nat.size_le]
  apply (Nat.pow_le_pow_left (denom_bound A height) t).trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega)))

end Rigidity.E3.Poly
