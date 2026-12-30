import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordSum
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


open scoped Kronecker
variable [DecidableEq ι] (S : System ι ι α) (k : Fin 3) (M : Point α d)

def actLetter (ι : Type) [DecidableEq ι] (k : Fin 3) (M : Point α d) (i : α) :=
  (1 : Matrix ι ι ℚ) ⊗ₖ Block.embed (d := d) k (M k i)

omit [Fintype α] in
lemma System.letter_comm (i j : α) :
    S.letter k d i * actLetter ι k M j = actLetter ι k M j * S.letter k d i := by
  simp only [letter,actLetter,← mul_kronecker_mul,unitTensor,Matrix.one_mul,Matrix.mul_one]

lemma System.erase_comm (i : α) :
    (S.erase k).eval M * actLetter ι k M i = actLetter ι k M i * (S.erase k).eval M := by
  simp only [eval_kron,actLetter,erase,Matrix.mul_add,Matrix.add_mul,Matrix.sum_mul,Matrix.mul_sum,
    ← mul_kronecker_mul,unitTensor,Matrix.one_mul,Matrix.mul_one]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  by_cases h : j = k
  · simp [h]
  rw [(Block.embed_commute (d := d) h (M j a) (M k i)).eq]

lemma System.eval_split :
    S.eval M = (S.erase k).eval M + ∑ i, S.letter k d i * actLetter ι k M i := by
  simp only [eval_kron,erase,letter,actLetter,← mul_kronecker_mul,Matrix.mul_one,
    unitTensor,Matrix.one_mul,add_assoc]
  congr 1
  conv_lhs => rw [← sum_erase_add _ _ (mem_univ k)]
  congr 1
  rw [← sum_erase_add _ (fun l => ∑ i, (if l = k then 0 else S.coeff l i) ⊗ₖ
      Block.embed (d := d) l (M l i)) (mem_univ k)]
  simp only [if_true,zero_kronecker,sum_const_zero,add_zero]
  exact sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]

theorem System.word_expansion (t : ℕ) :
    wordSum (actLetter ι k M) t (S.word k M t) = S.eval M ^ t := by
  rw [S.eval_split k M]
  exact wordSum_pow _ _ _ (S.erase_comm k M) (S.letter_comm k M) t t le_rfl


lemma wordSum_entry_zero (a b : ι) (u : Block.TensorIndex d)
    (n : ℕ) (f : List α → Matrix (ι × Block.TensorIndex d) (ι × Block.TensorIndex d) ℚ)
    (h : ∀ w : List α, w.length ≤ n → ∀ v, f w (a,u) (b,v) = 0)
    (v : Block.TensorIndex d) :
    wordSum (actLetter ι k M) n f (a,u) (b,v) = 0 := by
  induction n generalizing f v with
  | zero => exact h [] le_rfl v
  | succ n ih =>
    rw [wordSum,Matrix.add_apply,h [] (Nat.zero_le _),zero_add,Matrix.sum_apply]
    apply sum_eq_zero
    intro i _
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    rintro ⟨c,x⟩ _
    by_cases e : c = b
    · subst c
      rw [ih (fun w => f (i :: w)) (fun w hw => h (i :: w) (by simpa)) x,zero_mul]
    simp [actLetter,Matrix.one_apply,e]

/-- Every nonzero entry of a power yields a nonzero coefficient at a
word in the chosen class, of length at most the exponent. -/
theorem System.word_of_power {a b : ι} {u v : Block.TensorIndex d} {t : ℕ}
    (h : (S.eval M ^ t) (a,u) (b,v) ≠ 0) :
    ∃ w : List α, w.length ≤ t ∧ ∃ x, S.word k M t w (a,u) (b,x) ≠ 0 := by
  by_contra! z
  rw [← S.word_expansion k M t] at h
  exact h (wordSum_entry_zero k M a b u t _ z v)

end Rigidity.E3.PC
