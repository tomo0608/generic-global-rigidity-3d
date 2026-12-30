import Rigidity.Euclidean3.Complexity.Arithmetic.PolyGcdSteps

/-! Binary gcd in polynomial time. We allot two Euclidean rounds per
input bit of the second word. All intermediate registers fit in the
larger of the original two bit lengths. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def packed (p : ℕ × ℕ) := registers p.1 p.2

def gcdStep (s : Word) : Word :=
  if sndNat s = 0 then s else registers (sndNat s) (fstNat s % sndNat s)

theorem gcdStep_computes {s : Args m → Word} (hs : Computes s) :
    Computes (fun x => gcdStep (s x)) :=
  (snd_computes hs).ifEq (ComputesBin.const 0) hs
    (registers_computes (snd_computes hs) ((fst_computes hs).mod (snd_computes hs)))

theorem gcdStep_spec (p : ℕ × ℕ) : gcdStep (packed p) = packed (euclid p) := by
  unfold packed gcdStep euclid
  simp only [fst_registers,snd_registers]
  split <;> rfl

theorem gcdStep_iter (p : ℕ × ℕ) (i : ℕ) :
    gcdStep^[i] (packed p) = packed (euclid^[i] p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,gcdStep_spec]

theorem euclid_bits (u v : Word) (i : ℕ) :
    max (euclid^[i] (value u,value v)).1 (euclid^[i] (value u,value v)).2 <
      2^(max u.length v.length) := by
  apply (euclid_iter_bound _ _).trans_lt
  exact max_lt ((value_lt u).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    ((value_lt v).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem gcdStep_length (u v : Word) (i : ℕ) :
    (gcdStep^[i] (registers (value u) (value v))).length ≤
      max u.length v.length + 1 + (max u.length v.length + max u.length v.length) := by
  change (gcdStep^[i] (packed (value u,value v))).length ≤ _
  rw [gcdStep_iter]
  have h := max_lt_iff.mp (euclid_bits u v i)
  exact registers_bound h.1 h.2

def gcd (u v : Word) : Word := (Nat.gcd (value u) (value v)).bits

@[simp] theorem value_gcd (u v : Word) : value (gcd u v) = Nat.gcd (value u) (value v) :=
  value_bits _

theorem canonical_gcd (u v : Word) : Canonical (gcd u v) := canonical_bits _

theorem gcd_length (u v : Word) : (gcd u v).length ≤ max u.length v.length := by
  have h := euclid_bits u v (2*v.length)
  rw [euclid_finish v.length _ (value_lt v)] at h
  exact bits_length_le (max_lt_iff.mp h).1

theorem gcd_run (u v : Word) :
    leftWord (gcdStep^[(v ++ v).length] (registers (value u) (value v))) = gcd u v := by
  rw [List.length_append,← two_mul]
  change leftWord (gcdStep^[2*v.length] (packed (value u,value v))) = _
  rw [gcdStep_iter,euclid_finish v.length _ (value_lt v)]
  exact left_join _ _

theorem gcd_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => gcd (u x) (v x)) := by
  obtain ⟨p,hp⟩ := hu.length
  obtain ⟨q,hq⟩ := hv.length
  let b := p+q
  have init := registers_computes hu.binValue hv.binValue
  have step := gcdStep_computes (proj (0 : Fin (m+1)))
  have run : Computes (fun x => gcdStep^[(v x ++ v x).length]
      (registers (value (u x)) (value (v x)))) := by
    apply init.iterate (hv.append hv) step (b+1+(b+b))
    intro x i _
    apply (gcdStep_length (u x) (v x) i).trans
    simp only [b,eval_add,eval_one]
    have := hp x
    have := hq x
    omega
  exact run.leftWord.congr fun x => gcd_run (u x) (v x)

end Binary

theorem ComputesBin.gcd {m : ℕ} {f g : Args m → ℕ} (hf : ComputesBin f) (hg : ComputesBin g) :
    ComputesBin (fun x => Nat.gcd (f x) (g x)) := by
  simpa only [ComputesBin,Binary.gcd,Binary.value_bits] using Binary.gcd_computes hf.bits hg.bits

end Rigidity.E3.Poly
