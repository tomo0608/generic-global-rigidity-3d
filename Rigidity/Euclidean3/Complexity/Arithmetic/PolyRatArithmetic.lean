import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRatCode

/-! Normalization by gcd and exact signed division. The denominator-zero
case follows the field convention, including for the reciprocal of zero. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

theorem rat_mul_parts (q r : ℚ) :
    q * r = Rat.divInt (q.num * r.num) ((q.den : ℤ) * r.den) := by
  rw [← Rat.divInt_mul_divInt',Rat.num_divInt_den,Rat.num_divInt_den]

theorem rat_inv_parts (q : ℚ) : q⁻¹ = Rat.divInt (q.den : ℤ) q.num := by
  rw [← Rat.inv_divInt',Rat.num_divInt_den]

theorem ComputesInt.divInt {f g : Args m → ℤ} (hf : ComputesInt f) (hg : ComputesInt g) :
    ComputesRat (fun x => Rat.divInt (f x) (g x)) := by
  have gcd := hf.gcd hg
  apply ComputesRat.ofParts
  · simp only [Rat.num_mk]
    exact (hg.sign.mul hf).div gcd.intCast
  simp only [Rat.den_mk]
  apply (hg.ifEq (ComputesInt.const 0) (ComputesBin.const 1).bits
    (hg.natAbs.div gcd).bits).congr
  intro x
  simp only [apply_ite Nat.bits]

theorem Computes.decodeRat {u : Args m → Word} (hu : Computes u) :
    ComputesRat (fun x => Poly.decodeRat (u x)) :=
  hu.leftWord.decodeInt.divInt hu.rightWord.binValue.intCast

namespace ComputesRat
variable {f g : Args m → ℚ}

theorem add (hf : ComputesRat f) (hg : ComputesRat g) :
    ComputesRat (fun x => f x + g x) := by
  have n := (hf.num.mul hg.den.intCast).add (hf.den.intCast.mul hg.num)
  have d := hf.den.intCast.mul hg.den.intCast
  exact (n.divInt d).congr (fun x => (Rat.add_num_den _ _).symm)

theorem sub (hf : ComputesRat f) (hg : ComputesRat g) :
    ComputesRat (fun x => f x - g x) :=
  (hf.add hg.neg).congr (by simp [sub_eq_add_neg])

theorem mul (hf : ComputesRat f) (hg : ComputesRat g) :
    ComputesRat (fun x => f x * g x) :=
  ((hf.num.mul hg.num).divInt (hf.den.intCast.mul hg.den.intCast)).congr
    (fun _ => (rat_mul_parts _ _).symm)

theorem inv (hf : ComputesRat f) : ComputesRat (fun x => (f x)⁻¹) :=
  (hf.den.intCast.divInt hf.num).congr (fun _ => (rat_inv_parts _).symm)

theorem div (hf : ComputesRat f) (hg : ComputesRat g) :
    ComputesRat (fun x => f x / g x) :=
  (hf.mul hg.inv).congr (by simp [div_eq_mul_inv])

theorem iteEq {a b : Args m → ℚ} (hf : ComputesRat f) (hg : ComputesRat g)
    (ha : ComputesRat a) (hb : ComputesRat b) :
    ComputesRat (fun x => if f x = g x then a x else b x) := by
  apply (hf.ifEq hg ha.bits hb.bits).congr
  intro x
  simp only [apply_ite encodeRat]

end ComputesRat

end Rigidity.E3.Poly
