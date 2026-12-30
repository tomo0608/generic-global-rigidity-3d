import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinaryMul

/-! Polynomial-time arithmetic on binary naturals. `ComputesBin f` uses
the canonical little-endian representation `Nat.bits` of the result. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

/-- Bit lengths, including the sizes of intermediate words, are measured
against the total input bit length. -/
def ComputesBin (f : Args m → ℕ) : Prop := Computes (fun x => (f x).bits)

theorem Computes.binValue {u : Args m → Word} (hu : Computes u) :
    ComputesBin (fun x => Binary.value (u x)) := Binary.normalize_computes hu

namespace ComputesBin
variable {f g : Args m → ℕ} {u v : Args m → Word}

theorem const (n : ℕ) : ComputesBin (fun _ : Args m => n) := Poly.const _

theorem bits (hf : ComputesBin f) : Computes (fun x => (f x).bits) := hf

theorem weaken (hf : ComputesBin f) :
    ComputesBin (fun z : Args (m+1) => f (Fin.tail z)) := hf.bits.weaken

theorem length (hf : ComputesBin f) :
    ∃ b : Polynomial ℕ, ∀ x, (f x).size ≤ b.eval (size x) := by
  simpa only [Nat.size_eq_bits_len] using hf.bits.length

theorem add (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => f x + g x) := by
  simpa only [ComputesBin,Binary.add,Binary.value_bits] using Binary.add_computes hf.bits hg.bits

theorem sub (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => f x - g x) := by
  simpa only [ComputesBin,Binary.sub,Binary.value_bits] using Binary.sub_computes hf.bits hg.bits

theorem mul (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => f x * g x) := by
  simpa only [ComputesBin,Binary.mul,Binary.value_bits] using Binary.mul_computes hf.bits hg.bits

theorem ifLt (hf : ComputesBin f) (hg : ComputesBin g) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x < g x then u x else v x) := by
  simpa only [Binary.value_bits] using Binary.ifLt hf.bits hg.bits hu hv

theorem ifLe (hf : ComputesBin f) (hg : ComputesBin g) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x ≤ g x then u x else v x) := by
  simpa only [Binary.value_bits] using Binary.ifLe hf.bits hg.bits hu hv

theorem ifEq (hf : ComputesBin f) (hg : ComputesBin g) (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if f x = g x then u x else v x) := by
  simpa only [Binary.value_bits] using Binary.ifEq hf.bits hg.bits hu hv

theorem min (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => Min.min (f x) (g x)) := by
  apply (hf.ifLe hg hf.bits hg.bits).congr
  intro x
  simp only [min_def,apply_ite Nat.bits]

theorem max (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => Max.max (f x) (g x)) := by
  apply (hf.ifLe hg hg.bits hf.bits).congr
  intro x
  simp only [max_def,apply_ite Nat.bits]

end ComputesBin

/-- The length of a word as a canonical binary number, by counting the
bits and incrementing a binary accumulator once per input bit. -/
theorem Computes.binLength {u : Args m → Word} (hu : Computes u) :
    ComputesBin (fun x => (u x).length) := by
  obtain ⟨p,hp⟩ := hu.length
  have hs := Binary.add_computes (proj (Fin.succ (0 : Fin (m+1)))) (const [true])
  refine hu.recIndex (fun _ i => i.bits) (const (0 : ℕ).bits) hs p ?_ ?_
  · intro x i hi
    exact (Binary.bits_length_le (Nat.lt_two_pow_self (n := i))).trans (hi.trans (hp x))
  intro x i _
  simp only [Fin.cons_succ,Fin.cons_zero,Binary.add,Binary.value_bits]
  rfl

end Rigidity.E3.Poly
