import Rigidity.Euclidean3.Complexity.Arithmetic.PolyIntArithmetic

/-! Signed Euclidean division and basic height estimates. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}
namespace ComputesInt
variable {f g : Args m → ℤ}

theorem div (hf : ComputesInt f) (hg : ComputesInt g) :
    ComputesInt (fun x => f x / g x) := by
  have q := hf.tdiv hg
  have r := hf.natAbs.mod hg.natAbs
  apply (hf.ifNeg (r.ifEq (ComputesBin.const 0) q.bits (q.sub hg.sign).bits) q.bits).congr
  intro x
  dsimp only
  simp only [← Nat.dvd_iff_mod_eq_zero,Int.natAbs_dvd_natAbs,Int.tdiv_eq_ediv]
  by_cases h : f x < 0
  · by_cases d : g x ∣ f x <;> simp [h,not_le.mpr h,d]
  simp [h,le_of_not_gt h]

theorem mod (hf : ComputesInt f) (hg : ComputesInt g) :
    ComputesInt (fun x => f x % g x) := by
  refine (hf.sub (hg.mul (hf.div hg))).congr ?_
  intro x
  have := Int.ediv_add_emod (f x) (g x)
  omega

theorem gcd (hf : ComputesInt f) (hg : ComputesInt g) :
    ComputesBin (fun x => (f x).gcd (g x)) := hf.natAbs.gcd hg.natAbs

end ComputesInt

theorem natSize_mul (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem natSize_add (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le,pow_succ]
  have x := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left a.size b.size))
  have y := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right a.size b.size))
  omega

theorem intSize_mul (a b : ℤ) :
    (a*b).natAbs.size ≤ a.natAbs.size + b.natAbs.size := by
  rw [Int.natAbs_mul]
  exact natSize_mul _ _

theorem intSize_add (a b : ℤ) :
    (a+b).natAbs.size ≤ max a.natAbs.size b.natAbs.size + 1 :=
  (Nat.size_le_size (Int.natAbs_add_le _ _)).trans (natSize_add _ _)

theorem intSize_sub (a b : ℤ) :
    (a-b).natAbs.size ≤ max a.natAbs.size b.natAbs.size + 1 :=
  (Nat.size_le_size (Int.natAbs_sub_le _ _)).trans (natSize_add _ _)

end Rigidity.E3.Poly
