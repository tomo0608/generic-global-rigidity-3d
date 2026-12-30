import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicSelect

/-! A three-parameter rational search followed by coordinatewise
rounding to bounded nonnegative integers. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {d : ℕ} [NeZero d] (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ)
  (M : α → Matrix (Fin d) (Fin d) ℚ)

def roundBlock (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ)
    (M : α → Matrix (Fin d) (Fin d) ℚ) (l : List (α × Fin d × Fin d)) :=
  descendBlow B A (rationalSelect B A M) l

variable (l : List (α × Fin d × Fin d)) (all : ∀ i, i ∈ l)
include all

theorem roundBlock_spec :
    ∃ r, (blow B A M).rank ≤ d * r ∧ d * r ≤ (blow B A (roundBlock B A M l)).rank := by
  obtain ⟨r,le,hi⟩ := rationalSelect_spec B A M
  refine ⟨r,le,hi.trans ?_⟩
  simpa using blow_descent B A (rationalSelect B A M) l all

omit [NeZero d] in
theorem roundBlock_bound (i : α) (a b : Fin d) :
    ∃ z : ℕ, z ≤ Fintype.card κ * d ∧ roundBlock B A M l i a b = (z : ℚ) :=
  descendBlow_bound B A _ l all i a b

theorem roundBlock_step (r : ℕ) (h : d * r < (blow B A M).rank) :
    d * (r+1) ≤ (blow B A (roundBlock B A M l)).rank := by
  obtain ⟨s,hs,k⟩ := roundBlock_spec B A M l all
  exact (Nat.mul_le_mul_left d (Nat.lt_of_mul_lt_mul_left (h.trans_le hs))).trans k

end Rigidity.E3.PC
