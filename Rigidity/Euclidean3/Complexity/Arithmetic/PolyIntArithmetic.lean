import Rigidity.Euclidean3.Complexity.Arithmetic.PolyIntCode

/-! Compute with the nonnegative and negative parts of signed inputs.
Every result is converted back to the same canonical sign-magnitude code. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}
namespace ComputesInt
variable {f g : Args m → ℤ} {u v : Args m → Word}

theorem neg (hf : ComputesInt f) : ComputesInt (fun x => -f x) :=
  (ofDiff hf.negPart hf.posPart).congr (by intro x; omega)

theorem add (hf : ComputesInt f) (hg : ComputesInt g) : ComputesInt (fun x => f x + g x) :=
  (ofDiff (hf.posPart.add hg.posPart) (hf.negPart.add hg.negPart)).congr (by intro x; omega)

theorem sub (hf : ComputesInt f) (hg : ComputesInt g) : ComputesInt (fun x => f x - g x) :=
  (hf.add hg.neg).congr (by simp [sub_eq_add_neg])

theorem mul (hf : ComputesInt f) (hg : ComputesInt g) : ComputesInt (fun x => f x * g x) := by
  have p := (hf.posPart.mul hg.posPart).add (hf.negPart.mul hg.negPart)
  have q := (hf.posPart.mul hg.negPart).add (hf.negPart.mul hg.posPart)
  refine (ofDiff p q).congr ?_
  intro x
  push_cast
  conv_rhs =>
    rw [show f x = ((f x).toNat : ℤ) - (-f x).toNat by omega,
        show g x = ((g x).toNat : ℤ) - (-g x).toNat by omega]
  ring

theorem ifLt (hf : ComputesInt f) (hg : ComputesInt g) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x < g x then u x else v x) :=
  ((hf.sub hg).ifNeg hu hv).congr (by simp [sub_neg])

theorem ifLe (hf : ComputesInt f) (hg : ComputesInt g) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x ≤ g x then u x else v x) := by
  apply (hg.ifLt hf hv hu).congr
  intro x
  split <;> split <;> first | rfl | omega

theorem sign (hf : ComputesInt f) : ComputesInt (fun x => (f x).sign) := by
  apply (hf.ifNeg (const (-1)).bits
    (hf.ifEq (const 0) (const 0).bits (const 1).bits)).congr
  intro x
  dsimp only
  split
  · rename_i h
    rw [Int.sign_eq_neg_one_of_neg h]
  split
  · rename_i h
    simp [h]
  rw [Int.sign_eq_one_of_pos (by omega)]

theorem tdivNat {a : Args m → ℕ} (hf : ComputesInt f) (ha : ComputesBin a) :
    ComputesInt (fun x => (f x).tdiv (a x)) := by
  have q := (hf.natAbs.div ha).intCast
  apply (hf.ifNeg q.neg.bits q.bits).congr
  intro x
  dsimp only
  split
  · rw [Int.ofNat_tdiv,← Int.neg_tdiv,show -((f x).natAbs : ℤ) = f x by omega]
  rw [Int.ofNat_tdiv,show ((f x).natAbs : ℤ) = f x by omega]

theorem tdiv (hf : ComputesInt f) (hg : ComputesInt g) :
    ComputesInt (fun x => (f x).tdiv (g x)) := by
  have q := hf.tdivNat hg.natAbs
  apply (hg.ifNeg q.neg.bits q.bits).congr
  intro x
  dsimp only
  split
  · rw [← Int.tdiv_neg,show -((g x).natAbs : ℤ) = g x by omega]
  rw [show ((g x).natAbs : ℤ) = g x by omega]

end ComputesInt

theorem Computes.decodeInt {u : Args m → Word} (hu : Computes u) :
    ComputesInt (fun x => Poly.decodeInt (u x)) := by
  have mag := hu.tail.binValue.intCast
  apply (Binary.byBit hu (fun b x =>
    if b then encodeInt (-(Binary.value (u x).tail : ℤ)) else encodeInt (Binary.value (u x).tail))
    (by intro b; cases b; exact mag.bits; exact mag.neg.bits)).congr
  intro x
  simp only [Poly.decodeInt,apply_ite encodeInt]

end Rigidity.E3.Poly
