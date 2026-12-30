import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockTensor
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicRational

/-! Three coordinate classes of noncommuting variables, including
an affine term and arbitrary rational coefficient matrices. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.PC

structure System (ι κ α : Type) where
  base : Matrix ι κ ℚ
  coeff : Fin 3 → α → Matrix ι κ ℚ

abbrev Point (α : Type) (d : Fin 3 → ℕ) :=
  (k : Fin 3) → α → Matrix (Fin (d k)) (Fin (d k)) ℚ

variable {ι κ α : Type} [Fintype α] {d : Fin 3 → ℕ}

def System.eval (S : System ι κ α) (M : Point α d) :
    Matrix (ι × Block.TensorIndex d) (κ × Block.TensorIndex d) ℚ :=
  Matrix.of fun a b => (if a.2 = b.2 then S.base a.1 b.1 else 0) +
    ∑ k, ∑ i, S.coeff k i a.1 b.1 * Block.embed (d := d) k (M k i) a.2 b.2

end Rigidity.E3.PC
