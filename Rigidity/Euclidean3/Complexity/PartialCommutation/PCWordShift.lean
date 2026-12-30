import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordShiftPoint

/-! Reading a noncommutative word coefficient as an entry of an
ordinary matrix power. Only the selected axis grows, by the number
of states in the shift. -/
noncomputable section
open Finset Matrix
open scoped Classical Kronecker
namespace Rigidity.E3.PC
variable {ι α : Type} [Fintype α] {d : Fin 3 → ℕ}
  (S : System ι ι α) (k : Fin 3) (M : Point α d) (w : List α)

namespace WordShift

lemma erase_eval (a b : ι) (u v : Block.TensorIndex d) :
    ((S.erase k).eval M) (a,u) (b,v) =
      (if u = v then S.base a b else 0) +
      ∑ j ∈ univ.erase k, ∑ i, S.coeff j i a b * Block.embed (d := d) j (M j i) u v := by
  simp only [System.eval,System.erase,of_apply]
  rw [← sum_erase_add _ _ (mem_univ k)]
  simp only [if_pos rfl,if_true,zero_apply,zero_mul,sum_const_zero,add_zero]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [if_neg (mem_erase.mp hj).1]

lemma shift_eval :
    (S.eval (wordShift k M w)).submatrix (indexEquiv ι d k w) (indexEquiv ι d k w) =
      walk ((S.erase k).eval M) (S.letter k d) w := by
  ext ⟨⟨a,u⟩,x⟩ ⟨⟨b,v⟩,y⟩
  change (if wordIndex k w u x = wordIndex k w v y then S.base a b else 0) +
      (∑ j, ∑ i, S.coeff j i a b * Block.embed (d := d * wordFactor k w) j
        (wordShift k M w j i) (wordIndex k w u x) (wordIndex k w v y)) =
    (if x = y then ((S.erase k).eval M) (a,u) (b,v) else 0) +
      ∑ i, S.letter k d i (a,u) (b,v) * entry w i x.val y.val
  rw [← sum_erase_add _ _ (mem_univ k),← add_assoc]
  congr 1
  · simp only [wordIndex_eq,erase_eval]
    by_cases e : x = y
    · simp only [e,and_true,if_true]
      congr 1
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i _
      rw [aux_embed k M w u v _ _ (mem_erase.mp hj).1,if_pos rfl]
    simp only [e,and_false,if_false,zero_add]
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro i _
    rw [aux_embed k M w u v _ _ (mem_erase.mp hj).1,if_neg e,mul_zero]
  apply sum_congr rfl
  intro i _
  rw [main_embed]
  by_cases h : u = v <;> simp [System.letter,unitTensor,Matrix.one_apply,h]

end WordShift

variable [Fintype ι] [DecidableEq ι]

theorem word_shift (S : System ι ι α) (k : Fin 3) (M : Point α d)
    (t : ℕ) (w : List α) (a b : ι) (u v : Block.TensorIndex d) :
    (S.eval (wordShift k M w) ^ t)
      (a,wordIndex k w u (Fin.last w.length)) (b,wordIndex k w v 0) =
        S.word k M t w (a,u) (b,v) := by
  let e := WordShift.indexEquiv ι d k w
  have power : (S.eval (wordShift k M w) ^ t).submatrix e e =
      WordShift.walk ((S.erase k).eval M) (S.letter k d) w ^ t := by
    have h := map_pow (Matrix.reindexAlgEquiv ℚ ℚ e.symm) (S.eval (wordShift k M w)) t
    change (S.eval (wordShift k M w) ^ t).submatrix e e =
      (S.eval (wordShift k M w) |>.submatrix e e) ^ t at h
    exact h.trans (congrArg (fun Z => Z ^ t) (WordShift.shift_eval S k M w))
  change (S.eval (wordShift k M w) ^ t).submatrix e e ((a,u),Fin.last _) ((b,v),0) = _
  rw [power,WordShift.walk_pow]
  simp [System.word]

theorem word_shift_nonzero (S : System ι ι α) (k : Fin 3) (M : Point α d)
    (t : ℕ) (w : List α) (a b : ι) (u v : Block.TensorIndex d)
    (nz : S.word k M t w (a,u) (b,v) ≠ 0) :
    ∃ u' v', (S.eval (wordShift k M w) ^ t) (a,u') (b,v') ≠ 0 :=
  ⟨_,_,(word_shift S k M t w a b u v).trans_ne nz⟩

theorem wordFactor_bound (S : System ι ι α) (k : Fin 3) (M : Point α d)
    (t : ℕ) (w : List α) (a b : ι) (u v : Block.TensorIndex d)
    (nz : S.word k M t w (a,u) (b,v) ≠ 0) (j : Fin 3) :
    (d * wordFactor k w) j ≤ d j * (t+1) := by
  have l : w.length ≤ t := by
    by_contra! h
    apply nz
    rw [System.word,wordCoeff_long _ _ t w h]
    rfl
  apply Nat.mul_le_mul_left
  unfold wordFactor
  split <;> omega

omit [Fintype α] in
theorem wordFactor_same (k : Fin 3) (w : List α) (j : Fin 3) (ne : j ≠ k) :
    (d * wordFactor k w) j = d j := by simp [wordFactor,ne]

omit [Fintype α] in
theorem wordFactor_size (k : Fin 3) (w : List α) :
    (d * wordFactor k w) k = d k * (w.length+1) := by simp [wordFactor]

omit [Fintype α] in
theorem wordFactor_volume (k : Fin 3) (w : List α) :
    Block.volume (d * wordFactor k w) = Block.volume d * (w.length+1) := by
  rw [volume_product,Block.volume_eq (wordFactor k w)]
  simp [wordFactor]

omit [Fintype α] in
theorem wordFactor_pos (k : Fin 3) (w : List α) (pos : ∀ j, 0 < d j) (j : Fin 3) :
    0 < (d * wordFactor k w) j := by
  apply Nat.mul_pos (pos j)
  unfold wordFactor
  split <;> omega

end Rigidity.E3.PC
