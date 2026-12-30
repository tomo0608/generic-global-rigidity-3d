import Rigidity.Euclidean3.Complexity.PartialCommutation.PCTransform
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCInflate
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable {μ ν : Type}

def System.direction (S : System ι κ α) (f : μ → ι) (g : ν → κ) : System μ ν α where
  base := 0
  coeff k i := (S.coeff k i).submatrix f g

def scalePoint (z : ℚ) (M : Point α d) : Point α d := fun k i => z • M k i

omit [Fintype ι] [Fintype κ] in
theorem System.eval_scale_apply (S : System ι κ α) (M : Point α d) (z : ℚ)
    (f : μ → ι) (g : ν → κ) (a : μ) (b : ν) (x y : Block.TensorIndex d) :
    S.eval (scalePoint z M) (f a,x) (g b,y) =
      (if x = y then S.base (f a) (g b) else 0) +
      z * (S.direction f g).eval M (a,x) (b,y) := by
  simp only [eval,direction,scalePoint,of_apply,zero_apply,ite_self,zero_add,submatrix_apply,
    Block.embed,smul_apply,smul_eq_mul,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  split <;> ring

variable (T : System (ι ⊕ μ) (ι ⊕ κ) α)

def System.schurL : System ι ι α :=
  ⟨0,fun k i => -((T.direction Sum.inl Sum.inl).coeff k i)⟩

def System.schurA : System ι κ α := T.direction Sum.inl Sum.inr
def System.schurB : System μ ι α := T.direction Sum.inr Sum.inl
def System.schurC : System μ κ α := T.direction Sum.inr Sum.inr

omit [Fintype ι] [Fintype κ] in
lemma System.schurL_eval (M : Point α d) :
    T.schurL.eval M = -((T.direction Sum.inl Sum.inl).eval M) := by
  ext a b
  simp [schurL,eval,direction,Finset.sum_neg_distrib]

variable [DecidableEq ι]

omit [Fintype ι] [Fintype κ] in
theorem System.normal_matrix (h : T.base = fromBlocks 1 0 0 0)
    (M : Point α d) (z : ℚ) :
    (T.eval (scalePoint z M)).submatrix (Equiv.sumProdDistrib ι μ (Block.TensorIndex d)).symm
      (Equiv.sumProdDistrib ι κ (Block.TensorIndex d)).symm =
    fromBlocks (1 - z • T.schurL.eval M) (z • T.schurA.eval M)
      (z • T.schurB.eval M) (z • T.schurC.eval M) := by
  ext (⟨a,x⟩|⟨a,x⟩) (⟨b,y⟩|⟨b,y⟩) <;>
    simp only [Matrix.submatrix_apply,Equiv.sumProdDistrib_symm_apply_left,
      Equiv.sumProdDistrib_symm_apply_right,eval_scale_apply,h,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply,ite_self,zero_add,
      sub_apply,smul_apply,smul_eq_mul,schurA,schurB,schurC,schurL_eval,neg_apply,mul_neg,
      sub_neg_eq_add]
  by_cases hx : x = y <;> simp [Matrix.one_apply,hx]

theorem System.normal_rank (h : T.base = fromBlocks 1 0 0 0)
    (M : Point α d) (z : ℚ) :
    (T.eval (scalePoint z M)).rank =
      (fromBlocks (1 - z • T.schurL.eval M) (z • T.schurA.eval M)
        (z • T.schurB.eval M) (z • T.schurC.eval M)).rank := by
  rw [← T.normal_matrix h,Matrix.rank_submatrix]

end Rigidity.E3.PC
