import Rigidity.Euclidean3.Complexity.Arithmetic.PolyGcd

/-! A signed integer has a sign bit followed by its absolute value in
little-endian binary. Decoding is total, and encoding always gives zero
the nonnegative sign. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def encodeInt (z : ℤ) : Word := decide (z < 0) :: z.natAbs.bits

def decodeInt (w : Word) : ℤ :=
  if Binary.low w then -(Binary.value w.tail : ℤ) else Binary.value w.tail

@[simp] theorem decode_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  simp only [decodeInt,encodeInt,Binary.low,List.head?_cons,Option.getD_some,List.tail_cons,
    Binary.value_bits,decide_eq_true_eq]
  split <;> omega

theorem encodeInt_injective : Function.Injective encodeInt :=
  Function.LeftInverse.injective decode_encodeInt

@[simp] theorem encodeInt_length (z : ℤ) : (encodeInt z).length = z.natAbs.size + 1 := by
  simp [encodeInt,Nat.size_eq_bits_len]

theorem decodeInt_size (w : Word) : (decodeInt w).natAbs.size ≤ w.tail.length := by
  unfold decodeInt
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast,Nat.size_le]
    <;> exact Binary.value_lt _

def ComputesInt (f : Args m → ℤ) : Prop := Computes (fun x => encodeInt (f x))

namespace ComputesInt
variable {f g : Args m → ℤ} {u v : Args m → Word}

theorem bits (hf : ComputesInt f) : Computes (fun x => encodeInt (f x)) := hf

theorem const (z : ℤ) : ComputesInt (fun _ : Args m => z) := Poly.const _

theorem congr (hf : ComputesInt f) (h : ∀ x, f x = g x) : ComputesInt g := funext h ▸ hf

theorem weaken (hf : ComputesInt f) :
    ComputesInt (fun z : Args (m+1) => f (Fin.tail z)) := hf.bits.weaken

theorem natAbs (hf : ComputesInt f) : ComputesBin (fun x => (f x).natAbs) := hf.bits.tail

theorem length (hf : ComputesInt f) :
    ∃ b : Polynomial ℕ, ∀ x, (f x).natAbs.size ≤ b.eval (size x) := hf.natAbs.length

theorem ifNeg (hf : ComputesInt f) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x < 0 then u x else v x) := by
  apply (hf.bits.branch hv hv hu).congr
  intro x
  by_cases h : f x < 0 <;> simp [encodeInt,h]

theorem ifEq (hf : ComputesInt f) (hg : ComputesInt g) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x = g x then u x else v x) := by
  apply (hf.bits.ifEq hg.bits hu hv).congr
  intro x
  simp only [encodeInt_injective.eq_iff]

theorem posPart (hf : ComputesInt f) : ComputesBin (fun x => (f x).toNat) := by
  apply (hf.ifNeg (Poly.const []) hf.natAbs.bits).congr
  intro x
  dsimp only
  split
  · rw [show (f x).toNat = 0 by omega,Nat.zero_bits]
  rw [show (f x).toNat = (f x).natAbs by omega]

theorem negPart (hf : ComputesInt f) : ComputesBin (fun x => (-f x).toNat) := by
  apply (hf.ifNeg hf.natAbs.bits (Poly.const [])).congr
  intro x
  dsimp only
  split
  · rw [show (-f x).toNat = (f x).natAbs by omega]
  rw [show (-f x).toNat = 0 by omega,Nat.zero_bits]

theorem ofDiff {a b : Args m → ℕ} (ha : ComputesBin a) (hb : ComputesBin b) :
    ComputesInt (fun x => (a x : ℤ) - b x) := by
  apply (ha.ifLt hb ((hb.sub ha).bits.prefix true) ((ha.sub hb).bits.prefix false)).congr
  intro x
  unfold encodeInt
  split
  · rename_i h
    have lt : (a x : ℤ) - b x < 0 := by omega
    rw [decide_eq_true lt,show ((a x : ℤ) - b x).natAbs = b x - a x by omega]
  have ge : ¬ (a x : ℤ) - b x < 0 := by omega
  rw [decide_eq_false ge,show ((a x : ℤ) - b x).natAbs = a x - b x by omega]

end ComputesInt

theorem ComputesBin.intCast {a : Args m → ℕ} (ha : ComputesBin a) :
    ComputesInt (fun x => (a x : ℤ)) :=
  (ComputesInt.ofDiff ha (ComputesBin.const 0)).congr (by simp)

end Rigidity.E3.Poly
