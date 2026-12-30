import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRatHeight

/-! A polynomially bounded finite sum of exact rational numbers.
A new summand may depend on its unary index and the original inputs.
The additive bit-height estimate controls the entire accumulation. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

theorem ratHeight_sum_range (f : ℕ → ℚ) (n k : ℕ)
    (h : ∀ i, i < n → ratHeight (f i) ≤ k) :
    ratHeight (∑ i ∈ Finset.range n, f i) ≤ ratHeight 0 + n*(k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul]
    apply (ratHeight_add _ _).trans
    have pre := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have last := h n (Nat.lt_succ_self n)
    omega

namespace ComputesRat

theorem comp {n : ℕ} {f : Args n → ℚ} {g : Fin n → Args m → Word}
    (hf : ComputesRat f) (hg : ∀ i, Computes (g i)) :
    ComputesRat (fun x => f (fun i => g i x)) := hf.bits.comp hg

theorem sumRange {w : Args m → Word} {f : Args (m+1) → ℚ}
    (hf : ComputesRat f) (hw : Computes w) :
    ComputesRat (fun x => ∑ i ∈ Finset.range (w x).length, f (Fin.cons (unary i) x)) := by
  obtain ⟨p,hp⟩ := hw.length
  obtain ⟨q,hq⟩ := hf.length
  let a := fun x i => f (Fin.cons (unary i) x)
  let F := fun x n => ∑ i ∈ Finset.range n, a x i
  have init : ComputesRat (fun x => F x 0) := (const 0).congr (by simp [F])
  let rest := fun z : Args (m+2) => Fin.tail (Fin.tail z)
  have term : ComputesRat (fun z : Args (m+2) => f (Fin.cons (z 0) (rest z))) :=
    hf.bits.cons (proj 0) (g := rest) (fun i => proj i.succ.succ)
  have step := (proj (Fin.succ (0 : Fin (m+1)))).decodeRat.add term
  let bound := C 3 * (C (ratHeight 0) + p * (q.comp (p+X) + 1)) + C 3
  refine hw.recIndex (fun x n => encodeRat (F x n)) init.bits step.bits bound ?_ ?_
  · intro x n le
    have len := le.trans (hp x)
    have h (i) (hi : i < n) : ratHeight (a x i) ≤ q.eval (p.eval (size x) + size x) := by
      apply (hq _).trans
      apply mono
      rw [size_cons,unary_length]
      omega
    have sum := ratHeight_sum_range _ _ _ h
    apply (encodeRat_length_le _).trans
    simp only [bound,eval_add,eval_mul,eval_comp,eval_C,eval_X,eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))) _
  intro x i _
  simp only [rest,Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,decode_encodeRat,F,Finset.sum_range_succ]
  rfl

end ComputesRat

end Rigidity.E3.Poly
