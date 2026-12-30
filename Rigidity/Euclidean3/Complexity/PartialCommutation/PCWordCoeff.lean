import Rigidity.Euclidean3.Complexity.PartialCommutation.PCTransform
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


/-! Coefficients in one noncommuting class. Words are stored in reverse
order, so that extending a row by multiplication on the right is cons. -/
variable [DecidableEq ι] (R : Matrix ι ι ℚ) (X : α → Matrix ι ι ℚ)

def wordCoeff : ℕ → List α → Matrix ι ι ℚ
  | 0, [] => 1
  | 0, _ :: _ => 0
  | t+1, [] => wordCoeff t [] * R
  | t+1, i :: w => wordCoeff t (i :: w) * R + wordCoeff t w * X i

omit [Fintype α] in
lemma wordCoeff_long (t : ℕ) (w : List α) (h : t < w.length) :
    wordCoeff R X t w = 0 := by
  induction t generalizing w with
  | zero => cases w <;> simp_all [wordCoeff]
  | succ t ih =>
    cases w with
    | nil => simp at h
    | cons i w =>
      rw [wordCoeff,ih _ (by omega),ih _ (by simp at h; omega),Matrix.zero_mul,
        Matrix.zero_mul,zero_add]

def System.erase (S : System ι κ α) (k : Fin 3) : System ι κ α :=
  ⟨S.base,fun l i => if l = k then 0 else S.coeff l i⟩

open scoped Kronecker in
def System.letter (S : System ι κ α) (k : Fin 3) (d : Fin 3 → ℕ) (i : α) :=
  S.coeff k i ⊗ₖ unitTensor d

def System.word (S : System ι ι α) (k : Fin 3) (M : Point α d) :=
  wordCoeff ((S.erase k).eval M) (S.letter k d)

end Rigidity.E3.PC
