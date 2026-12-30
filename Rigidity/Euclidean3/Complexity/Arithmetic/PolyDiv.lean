import Rigidity.Euclidean3.Complexity.Arithmetic.PolyDivStep

/-! Total binary quotient and remainder, with the natural-number
conventions `a / 0 = 0` and `a % 0 = a`. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def div (u v : Word) : Word := (value u / value v).bits
def mod (u v : Word) : Word := (value u % value v).bits

@[simp] theorem value_div (u v : Word) : value (div u v) = value u / value v := value_bits _
@[simp] theorem value_mod (u v : Word) : value (mod u v) = value u % value v := value_bits _

theorem div_zero (u v : Word) (h : value v = 0) : div u v = [] := by simp [div,h]
theorem mod_zero (u v : Word) (h : value v = 0) : mod u v = normalize u := by
  simp [mod,normalize,h]

theorem div_length (u v : Word) : (div u v).length ≤ u.length :=
  bits_length_le ((Nat.div_le_self _ _).trans_lt (value_lt u))

theorem mod_length (u v : Word) : (mod u v).length ≤ u.length :=
  bits_length_le ((Nat.mod_le _ _).trans_lt (value_lt u))

theorem mod_length_right (u v : Word) (nz : value v ≠ 0) : (mod u v).length ≤ v.length :=
  bits_length_le ((Nat.mod_lt _ (Nat.pos_of_ne_zero nz)).trans (value_lt v))

theorem canonical_div (u v : Word) : Canonical (div u v) := canonical_bits _
theorem canonical_mod (u v : Word) : Canonical (mod u v) := canonical_bits _

theorem div_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => div (u x) (v x)) := by
  apply (divState_computes hu hv).leftWord.congr
  intro x
  exact left_join _ _

theorem mod_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => mod (u x) (v x)) := by
  apply (divState_computes hu hv).rightWord.congr
  intro x
  exact right_join _ _

end Binary
variable {m : ℕ} {f g : Args m → ℕ}

theorem ComputesBin.div (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => f x / g x) := by
  simpa only [ComputesBin,Binary.div,Binary.value_bits] using Binary.div_computes hf.bits hg.bits

theorem ComputesBin.mod (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => f x % g x) := by
  simpa only [ComputesBin,Binary.mod,Binary.value_bits] using Binary.mod_computes hf.bits hg.bits

end Rigidity.E3.Poly
