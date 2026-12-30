import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRat
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


variable {f g : Args m → ℕ}

theorem ComputesNat.bin (hf : ComputesNat f) : ComputesBin f := by
  simpa only [unary_length] using (Computes.binLength hf)

theorem ComputesNat.ratCast (hf : ComputesNat f) : ComputesRat (fun x => (f x : ℚ)) :=
  hf.bin.ratCast

theorem unary_prefix (n k : ℕ) :
    enumerate n (fun i => if i < k then [true] else []) = unary (min n k) := by
  induction n with
  | zero => simp [enumerate,unary]
  | succ n ih =>
    rw [enumerate,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    unfold enumerate at ih
    rw [ih]
    by_cases h : n < k
    · rw [if_pos h,min_eq_left h.le,min_eq_left h]
      exact List.replicate_append_replicate (m := 1) (n := n) (a := true)
    rw [if_neg h,List.append_nil,min_eq_right (by omega),min_eq_right (by omega)]

theorem ComputesBin.boundedUnary (hf : ComputesBin f) (hg : ComputesNat g)
    (le : ∀ x, f x ≤ g x) : ComputesNat f := by
  have a := hg.enumerate (fun x i => if i < f x then [true] else [])
    ((proj 0).binLength.ifLt hf.weaken (Poly.const [true]) (Poly.const []))
  exact a.congr fun x => by rw [unary_prefix,min_eq_right (le x)]

theorem ComputesNat.sub (hf : ComputesNat f) (hg : ComputesNat g) :
    ComputesNat (fun x => f x - g x) :=
  (hf.bin.sub hg.bin).boundedUnary hf (fun _ => Nat.sub_le _ _)

theorem ComputesNat.div (hf : ComputesNat f) (hg : ComputesNat g) :
    ComputesNat (fun x => f x / g x) :=
  (hf.bin.div hg.bin).boundedUnary hf (fun _ => Nat.div_le_self _ _)

theorem ComputesNat.mod (hf : ComputesNat f) (hg : ComputesNat g) :
    ComputesNat (fun x => f x % g x) :=
  (hf.bin.mod hg.bin).boundedUnary hf (fun _ => Nat.mod_le _ _)

end Rigidity.E3.Poly
