import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRat
import Rigidity.Euclidean3.Complexity.Arithmetic.PolyUnaryOps
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicInv

/-! Products of a unary number of exact rationals and polynomial evaluation
of the cyclic interpolation weights. The bound on factor heights adds over
the product, including when an accumulated value is zero. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

theorem ratHeight_prod_range (f : ℕ → ℚ) (n k : ℕ)
    (h : ∀ i, i < n → ratHeight (f i) ≤ k) :
    ratHeight (∏ i ∈ Finset.range n, f i) ≤ ratHeight 1 + n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Nat.succ_mul]
    apply (ratHeight_mul _ _).trans
    have pre := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have last := h n (Nat.lt_succ_self n)
    omega

namespace ComputesRat

theorem prodRange {w : Args m → Word} {f : Args (m+1) → ℚ}
    (hf : ComputesRat f) (hw : Computes w) :
    ComputesRat (fun x => ∏ i ∈ Finset.range (w x).length, f (Fin.cons (unary i) x)) := by
  obtain ⟨p,hp⟩ := hw.length
  obtain ⟨q,hq⟩ := hf.length
  let a := fun x i => f (Fin.cons (unary i) x)
  let F := fun x n => ∏ i ∈ Finset.range n, a x i
  have init : ComputesRat (fun x => F x 0) := (const 1).congr (by simp [F])
  let rest := fun z : Args (m+2) => Fin.tail (Fin.tail z)
  have term : ComputesRat (fun z : Args (m+2) => f (Fin.cons (z 0) (rest z))) :=
    hf.bits.cons (proj 0) (g := rest) (fun i => proj i.succ.succ)
  have step := (proj (Fin.succ (0 : Fin (m+1)))).decodeRat.mul term
  let bound := C 3 * (C (ratHeight 1) + p * (q.comp (p+X))) + C 3
  refine hw.recIndex (fun x n => encodeRat (F x n)) init.bits step.bits bound ?_ ?_
  · intro x n le
    have len := le.trans (hp x)
    have h (i) (hi : i < n) : ratHeight (a x i) ≤ q.eval (p.eval (size x) + size x) := by
      apply (hq _).trans
      apply mono
      rw [size_cons,unary_length]
      omega
    have prod := ratHeight_prod_range _ _ _ h
    apply (encodeRat_length_le _).trans
    simp only [bound,eval_add,eval_mul,eval_comp,eval_C,eval_X]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (prod.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))) _
  intro x i _
  simp only [rest,Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,decode_encodeRat,F,Finset.prod_range_succ]
  rfl

end ComputesRat

variable {d i j : Args m → ℕ} {z : Args m → ℚ}

theorem ComputesNat.prodRange (hd : ComputesNat d) (f : Args m → ℕ → ℚ)
    (hf : ComputesRat (fun y : Args (m+1) => f (Fin.tail y) (y 0).length)) :
    ComputesRat (fun x => ∏ l ∈ Finset.range (d x), f x l) := by
  apply (hf.prodRange hd).congr
  intro x
  simp only [Fin.tail_cons,Fin.cons_zero,unary_length]

theorem ComputesNat.sumRange (hd : ComputesNat d) (f : Args m → ℕ → ℚ)
    (hf : ComputesRat (fun y : Args (m+1) => f (Fin.tail y) (y 0).length)) :
    ComputesRat (fun x => ∑ l ∈ Finset.range (d x), f x l) := by
  apply (hf.sumRange hd).congr
  intro x
  simp only [Fin.tail_cons,Fin.cons_zero,unary_length]

theorem ComputesRat.pow (hz : ComputesRat z) (hd : ComputesNat d) :
    ComputesRat (fun x => z x ^ d x) :=
  (hd.prodRange (fun x _ => z x) hz.weaken).congr (by simp)

/-- Extend the interpolation weight to all natural arguments using
truncated subtraction and the field's total division operation. -/
def invDiffNat (d i j : ℕ) (z : ℚ) : ℚ :=
  (1 / (d : ℚ)) * z^(d-i) *
    ∑ s ∈ Finset.range d, ∑ l ∈ Finset.range s, (z^(j + (d-i)))^l

theorem invDiffNat_fin (d : ℕ) (i j : Fin d) (z : ℚ) :
    invDiffNat d i.val j.val z = PC.invDiff d i j z := by
  simp [invDiffNat,PC.invDiff]

theorem ComputesRat.invDiffNat (hz : ComputesRat z) (hd : ComputesNat d)
    (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => Poly.invDiffNat (d x) (i x) (j x) (z x)) := by
  unfold Poly.invDiffNat
  apply (((ComputesRat.const 1).div hd.ratCast).mul (hz.pow (hd.sub hi))).mul
  apply hd.sumRange
  apply (proj 0).natLength.sumRange
  exact (hz.pow (hj.add (hd.sub hi))).weaken.weaken.pow (proj 0).natLength

theorem ComputesRat.powLength {w : Args m → Word} (hz : ComputesRat z) (hw : Computes w) :
    ComputesRat (fun x => z x ^ (w x).length) :=
  hz.pow hw.natLength

/-- The sized formulation can use the finite indices directly, without
testing their bounds at run time. -/
theorem ComputesRat.invDiff {a b : ∀ x, Fin (d x)} (hz : ComputesRat z) (hd : ComputesNat d)
    (ha : ComputesNat (fun x => (a x).val)) (hb : ComputesNat (fun x => (b x).val)) :
    ComputesRat (fun x => PC.invDiff (d x) (a x) (b x) (z x)) :=
  (hz.invDiffNat hd ha hb).congr (fun x => invDiffNat_fin (d x) (a x) (b x) (z x))

end Rigidity.E3.Poly
