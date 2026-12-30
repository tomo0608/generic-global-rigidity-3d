import Rigidity.Euclidean3.Complexity.PartialCommutation.PCGraph
import Mathlib.Data.Matrix.Kronecker

/-! A constant change of bases acts on every finite tensor substitution. -/
noncomputable section
open Finset Matrix
open scoped Classical Kronecker
namespace Rigidity.E3.PC
variable {ι κ μ ν α : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]
  {d : Fin 3 → ℕ}

abbrev unitTensor (d : Fin 3 → ℕ) : Matrix (Block.TensorIndex d) (Block.TensorIndex d) ℚ := 1

omit [Fintype ι] [Fintype κ] in
lemma System.eval_kron (S : System ι κ α) (M : Point α d) :
    S.eval M = S.base ⊗ₖ unitTensor d +
      ∑ k, ∑ i, S.coeff k i ⊗ₖ Block.embed (d := d) k (M k i) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  simp [System.eval,unitTensor,Matrix.sum_apply,Matrix.one_apply,mul_ite]

def System.transform (S : System ι κ α) (P : Matrix μ ι ℚ) (Q : Matrix κ ν ℚ) :
    System μ ν α where
  base := P * S.base * Q
  coeff k i := P * S.coeff k i * Q

omit [Fintype μ] [Fintype ν] in
theorem System.transform_eval (S : System ι κ α) (P : Matrix μ ι ℚ) (Q : Matrix κ ν ℚ)
    (M : Point α d) :
    (S.transform P Q).eval M = P ⊗ₖ unitTensor d * S.eval M * Q ⊗ₖ unitTensor d := by
  simp only [System.eval_kron,System.transform,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,
    Matrix.sum_mul,← mul_kronecker_mul,unitTensor,Matrix.one_mul,Matrix.mul_one]

omit [Fintype μ] in
theorem System.transform_le (S : System ι κ α) (P : Matrix μ ι ℚ) (Q : Matrix κ ν ℚ)
    (M : Point α d) : ((S.transform P Q).eval M).rank ≤ (S.eval M).rank := by
  rw [S.transform_eval]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem System.transform_rank [DecidableEq ι] [DecidableEq κ]
    (S : System ι κ α) (P : Matrix μ ι ℚ) (Q : Matrix κ ν ℚ)
    (R : Matrix ι μ ℚ) (T : Matrix ν κ ℚ) (hp : R * P = 1) (hq : Q * T = 1)
    (M : Point α d) : ((S.transform P Q).eval M).rank = (S.eval M).rank := by
  have back : (S.transform P Q).transform R T = S := by
    have id (B : Matrix ι κ ℚ) : R * (P * B * Q) * T = B := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp,Matrix.one_mul,Matrix.mul_assoc,hq,Matrix.mul_one]
    simp only [transform,id]
  have low := (S.transform P Q).transform_le R T M
  rw [back] at low
  exact le_antisymm (S.transform_le P Q M) low

end Rigidity.E3.PC
