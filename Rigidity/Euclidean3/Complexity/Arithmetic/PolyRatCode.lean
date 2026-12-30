import Rigidity.Euclidean3.Complexity.Arithmetic.PolyInt

/-! Canonical exact rationals. The first field is a signed numerator, the
second field is the positive denominator in binary. The fields are those
of Lean's reduced rational. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def encodeRat (q : ℚ) : Word := joinWords (encodeInt q.num) q.den.bits

def decodeRat (w : Word) : ℚ :=
  Rat.divInt (decodeInt (leftWord w)) (Binary.value (rightWord w))

@[simp] theorem decode_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := by
  simp [decodeRat,encodeRat,Rat.num_divInt_den]

theorem encodeRat_injective : Function.Injective encodeRat :=
  Function.LeftInverse.injective decode_encodeRat

def ratHeight (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size

theorem ratHeight_pos (q : ℚ) : 0 < ratHeight q :=
  lt_of_lt_of_le (Nat.size_pos.mpr q.den_pos) (le_max_right _ _)

theorem encodeRat_length (q : ℚ) :
    (encodeRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  rw [encodeRat,join_length,encodeInt_length,Nat.size_eq_bits_len]
  omega

theorem encodeRat_length_le (q : ℚ) : (encodeRat q).length ≤ 3 * ratHeight q + 3 := by
  rw [encodeRat_length,ratHeight]
  omega

theorem ratHeight_le_length (q : ℚ) : ratHeight q ≤ (encodeRat q).length := by
  rw [encodeRat_length,ratHeight]
  omega

def ComputesRat (f : Args m → ℚ) : Prop := Computes (fun x => encodeRat (f x))

namespace ComputesRat
variable {f g : Args m → ℚ} {u v : Args m → Word}

theorem bits (hf : ComputesRat f) : Computes (fun x => encodeRat (f x)) := hf

theorem const (q : ℚ) : ComputesRat (fun _ : Args m => q) := Poly.const _

theorem congr (hf : ComputesRat f) (h : ∀ x, f x = g x) : ComputesRat g := funext h ▸ hf

theorem weaken (hf : ComputesRat f) :
    ComputesRat (fun z : Args (m+1) => f (Fin.tail z)) := hf.bits.weaken

theorem num (hf : ComputesRat f) : ComputesInt (fun x => (f x).num) :=
  hf.bits.leftWord.congr (fun _ => left_join _ _)

theorem den (hf : ComputesRat f) : ComputesBin (fun x => (f x).den) :=
  hf.bits.rightWord.congr (fun _ => right_join _ _)

theorem ofParts (hn : ComputesInt (fun x => (f x).num)) (hd : ComputesBin (fun x => (f x).den)) :
    ComputesRat f := hn.bits.joinWords hd.bits

theorem length (hf : ComputesRat f) :
    ∃ b : Polynomial ℕ, ∀ x, ratHeight (f x) ≤ b.eval (size x) := by
  obtain ⟨p,hp⟩ := hf.bits.length
  exact ⟨p,fun x => (ratHeight_le_length _).trans (hp x)⟩

theorem ifEq (hf : ComputesRat f) (hg : ComputesRat g) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x = g x then u x else v x) := by
  apply (hf.bits.ifEq hg.bits hu hv).congr
  intro x
  simp only [encodeRat_injective.eq_iff]

theorem ifZero (hf : ComputesRat f) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x = 0 then u x else v x) := hf.ifEq (const 0) hu hv

theorem neg (hf : ComputesRat f) : ComputesRat (fun x => -f x) := by
  apply ofParts
  · simp only [Rat.num_neg_eq_neg_num]
    exact hf.num.neg
  simpa only [Rat.den_neg_eq_den] using hf.den

end ComputesRat

theorem ComputesInt.ratCast {f : Args m → ℤ} (hf : ComputesInt f) :
    ComputesRat (fun x => (f x : ℚ)) := by
  apply ComputesRat.ofParts
  · simpa only [Rat.intCast_num] using hf
  simpa only [Rat.intCast_den] using (ComputesBin.const (m := m) 1)

theorem ComputesBin.ratCast {f : Args m → ℕ} (hf : ComputesBin f) :
    ComputesRat (fun x => (f x : ℚ)) := hf.intCast.ratCast.congr (by simp)

end Rigidity.E3.Poly
