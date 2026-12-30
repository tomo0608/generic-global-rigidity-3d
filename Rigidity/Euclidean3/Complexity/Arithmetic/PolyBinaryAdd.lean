import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinaryInvariant

/-! Arithmetic on arbitrary words with canonical results. The equivalence
with ripple carry/borrow proves polynomial time in the input bit lengths. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def add (u v : Word) : Word := (value u + value v).bits

def sub (u v : Word) : Word := (value u - value v).bits

def mul (u v : Word) : Word := (value u * value v).bits

@[simp] theorem value_add (u v : Word) : value (add u v) = value u + value v := value_bits _

@[simp] theorem value_sub (u v : Word) : value (sub u v) = value u - value v := value_bits _

@[simp] theorem value_mul (u v : Word) : value (mul u v) = value u * value v := value_bits _

theorem canonical_add (u v : Word) : Canonical (add u v) := canonical_bits _

theorem canonical_sub (u v : Word) : Canonical (sub u v) := canonical_bits _

theorem canonical_mul (u v : Word) : Canonical (mul u v) := canonical_bits _

theorem add_length (u v : Word) : (add u v).length ≤ max u.length v.length + 1 := by
  apply bits_length_le
  rw [pow_succ]
  have a := (value_lt u).trans_le (Nat.pow_le_pow_right (show 0 < 2 by decide)
    (le_max_left u.length v.length))
  have b := (value_lt v).trans_le (Nat.pow_le_pow_right (show 0 < 2 by decide)
    (le_max_right u.length v.length))
  omega

theorem sub_length (u v : Word) : (sub u v).length ≤ u.length :=
  bits_length_le ((Nat.sub_le _ _).trans_lt (value_lt u))

theorem mul_length (u v : Word) : (mul u v).length ≤ u.length + v.length := by
  apply bits_length_le
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt u) (value_lt v)

variable {u v y z : Args m → Word}

theorem add_computes (hu : Computes u) (hv : Computes v) :
    Computes (fun x => add (u x) (v x)) := by
  have h := run_computes hu hv false
  have bit := byBit h (fun b _ => [b]) (fun b => const [b])
  apply (normalize_computes (h.tail.append bit)).congr
  intro x
  exact congrArg Nat.bits (sum_value _ _)

theorem sub_computes (hu : Computes u) (hv : Computes v) :
    Computes (fun x => sub (u x) (v x)) := by
  have h := run_computes hu hv true
  have out := byBit h (fun b x => if b then [] else (run true (u x) (v x)).tail)
    (by intro b; cases b; exact h.tail; exact const [])
  apply (normalize_computes out).congr
  intro x
  exact congrArg Nat.bits (sub_value _ _)

theorem ifLt (hu : Computes u) (hv : Computes v) (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if value (u x) < value (v x) then y x else z x) := by
  have h := run_computes hu hv true
  apply (byBit h (fun b x => if b then y x else z x)
    (by intro b; cases b; exact hz; exact hy)).congr
  intro x
  simp only [borrowed]

theorem ifLe (hu : Computes u) (hv : Computes v) (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if value (u x) ≤ value (v x) then y x else z x) := by
  apply (ifLt hv hu hz hy).congr
  intro x
  split <;> split <;> first | rfl | omega

theorem ifEq (hu : Computes u) (hv : Computes v) (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if value (u x) = value (v x) then y x else z x) := by
  apply ((normalize_computes hu).ifEq (normalize_computes hv) hy hz).congr
  intro x
  have eq : normalize (u x) = normalize (v x) ↔ value (u x) = value (v x) :=
    ⟨fun e => by simpa using congrArg value e,congrArg Nat.bits⟩
  simp only [eq]

end Binary
end Rigidity.E3.Poly
