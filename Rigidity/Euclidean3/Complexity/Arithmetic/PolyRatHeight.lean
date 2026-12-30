import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRatArithmetic

/-! Bounds on the bit lengths of the reduced numerator and denominator.
The estimates are additive under multiplication and division. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

theorem rat_num_le (a b : ℤ) : (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
  have h : (Int.gcd a b : ℤ) ∣ b.sign * a :=
    dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)) _
  rw [Rat.num_mk,← Int.tdiv_eq_ediv_of_dvd h,Int.natAbs_tdiv]
  apply (Nat.div_le_self _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_sign]
  split <;> simp

theorem rat_den_le (a b : ℤ) : (Rat.divInt a b).den ≤ max 1 b.natAbs := by
  rw [Rat.den_mk]
  split
  · exact le_max_left _ _
  exact (Nat.div_le_self _ _).trans (le_max_right _ _)

theorem ratHeight_divInt (a b : ℤ) {k : ℕ} (pos : 0 < k)
    (ha : a.natAbs.size ≤ k) (hb : b.natAbs.size ≤ k) : ratHeight (Rat.divInt a b) ≤ k := by
  apply max_le
  · exact (Nat.size_le_size (rat_num_le _ _)).trans ha
  rw [Rat.den_mk]
  split
  · rw [Nat.size_one]; exact pos
  exact (Nat.size_le_size (Nat.div_le_self _ _)).trans hb

@[simp] theorem ratHeight_neg (q : ℚ) : ratHeight (-q) = ratHeight q := by
  simp only [ratHeight,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg]

theorem ratHeight_inv (q : ℚ) : ratHeight q⁻¹ ≤ ratHeight q := by
  rw [rat_inv_parts]
  apply ratHeight_divInt _ _ (ratHeight_pos q)
  · rw [Int.natAbs_natCast]
    exact le_max_right _ _
  exact le_max_left _ _

theorem ratHeight_mul (q r : ℚ) : ratHeight (q*r) ≤ ratHeight q + ratHeight r := by
  rw [rat_mul_parts]
  apply ratHeight_divInt _ _ (Nat.add_pos_left (ratHeight_pos q) _)
  · exact (intSize_mul _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact (natSize_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

theorem ratHeight_div (q r : ℚ) : ratHeight (q/r) ≤ ratHeight q + ratHeight r := by
  rw [div_eq_mul_inv]
  exact (ratHeight_mul _ _).trans (Nat.add_le_add_left (ratHeight_inv _) _)

theorem ratHeight_add (q r : ℚ) : ratHeight (q+r) ≤ ratHeight q + ratHeight r + 1 := by
  rw [Rat.add_num_den]
  apply ratHeight_divInt _ _ (Nat.succ_pos _)
  · apply (intSize_add _ _).trans
    apply Nat.add_le_add_right
    apply max_le
    · apply (intSize_mul _ _).trans
      rw [Int.natAbs_natCast]
      exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
    apply (intSize_mul _ _).trans
    rw [Int.natAbs_natCast]
    exact Nat.add_le_add (le_max_right _ _) (le_max_left _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  apply Nat.le_succ_of_le
  exact (natSize_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

theorem ratHeight_sub (q r : ℚ) : ratHeight (q-r) ≤ ratHeight q + ratHeight r + 1 := by
  simpa only [sub_eq_add_neg,ratHeight_neg] using ratHeight_add q (-r)

theorem ratHeight_decode (u : Word) : ratHeight (decodeRat u) ≤ max 1 u.length := by
  apply ratHeight_divInt _ _ (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _))
  · refine (decodeInt_size _).trans (le_trans ?_ (le_max_right _ _))
    simp only [leftWord,List.length_tail,List.length_take,List.length_drop]
    omega
  rw [Int.natAbs_natCast]
  have h := Nat.size_le.mpr (Binary.value_lt (rightWord u))
  refine h.trans (le_trans ?_ (le_max_right _ _))
  simp only [rightWord,List.length_drop]
  omega

end Rigidity.E3.Poly
