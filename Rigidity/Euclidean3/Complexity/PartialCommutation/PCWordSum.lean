import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordCoeff
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable [DecidableEq ι] (R : Matrix ι ι ℚ) (X Y : α → Matrix ι ι ℚ)

def wordSum : ℕ → (List α → Matrix ι ι ℚ) → Matrix ι ι ℚ
  | 0, f => f []
  | n+1, f => f [] + ∑ i, wordSum n (fun w => f (i :: w)) * Y i

omit [DecidableEq ι] in
lemma wordSum_add (n : ℕ) (f g : List α → Matrix ι ι ℚ) :
    wordSum Y n (fun w => f w + g w) = wordSum Y n f + wordSum Y n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum,ih,Matrix.add_mul,sum_add_distrib]
    abel

omit [DecidableEq ι] in
lemma wordSum_zero (n : ℕ) : wordSum Y n (fun _ => 0) = 0 := by
  induction n <;> simp_all [wordSum]

omit [DecidableEq ι] in
lemma wordSum_mul (comm : ∀ i, R * Y i = Y i * R) (n : ℕ) (f : List α → Matrix ι ι ℚ) :
    wordSum Y n (fun w => f w * R) = wordSum Y n f * R := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum,ih,Matrix.add_mul,Matrix.sum_mul,Matrix.mul_assoc,comm]

theorem wordSum_pow (cr : ∀ i, R * Y i = Y i * R) (cx : ∀ j i, X j * Y i = Y i * X j)
    (t n : ℕ) (h : t ≤ n) :
    wordSum Y n (wordCoeff R X t) = (R + ∑ i, X i * Y i)^t := by
  induction t generalizing n with
  | zero =>
    cases n with
    | zero => simp [wordSum,wordCoeff]
    | succ n => simp [wordSum,wordCoeff,wordSum_zero]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      let f := wordCoeff R X t
      have eq : wordSum Y (n+1) (wordCoeff R X (t+1)) =
          wordSum Y (n+1) (fun w => f w * R) +
          ∑ i, wordSum Y n (fun w => f w * X i) * Y i := by
        simp only [wordSum,wordCoeff,wordSum_add,Matrix.add_mul,sum_add_distrib,add_assoc,f]
      rw [eq,wordSum_mul _ _ cr,show f = wordCoeff R X t from rfl,ih _ (by omega),pow_succ,
        Matrix.mul_add,Matrix.mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [wordSum_mul _ _ (cx i),ih _ (by omega),Matrix.mul_assoc]

end Rigidity.E3.PC
