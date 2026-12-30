import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicRound
import Rigidity.Euclidean3.LocalRigidity.RankDescent

/-! Descent of a matrix substitution to bounded nonnegative integers.
A scalar coefficient for each block entry gives a pencil to which
the coordinate sweep applies directly. -/
noncomputable section
open Finset Matrix
namespace Rigidity.E3.PC
variable {K ι κ α : Type} [Fintype α] {d : ℕ}

lemma blow_map (K : Type) [Field K] [CharZero K]
    (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ) (N : α → Matrix (Fin d) (Fin d) ℚ) :
    (blow B A N).map (algebraMap ℚ K) =
      blow (B.map (algebraMap ℚ K)) (fun i => (A i).map (algebraMap ℚ K))
        (fun i => (N i).map (algebraMap ℚ K)) := by
  ext a b
  by_cases h : a.2 = b.2 <;> simp [blow,map_sum,h]

def blowBase (d : ℕ) (B : Matrix ι κ ℚ) : Matrix (ι × Fin d) (κ × Fin d) ℚ :=
  .of fun a b => if a.2 = b.2 then B a.1 b.1 else 0

def blowCoeffs (d : ℕ) (A : α → Matrix ι κ ℚ) (i : α × Fin d × Fin d) :
    Matrix (ι × Fin d) (κ × Fin d) ℚ :=
  .of fun a b => if a.2 = i.2.1 then if b.2 = i.2.2 then A i.1 a.1 b.1 else 0 else 0

variable [Field K] [CharZero K]
  (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ) (M : α → Matrix (Fin d) (Fin d) K)

lemma blow_as_affine :
    blow (B.map (algebraMap ℚ K)) (fun i => (A i).map (algebraMap ℚ K)) M =
      affine K (blowBase d B) (blowCoeffs d A) (fun i => M i.1 i.2.1 i.2.2) := by
  ext a b
  simp only [blow,affine,blowBase,blowCoeffs,of_apply,map_apply,add_apply,Matrix.sum_apply,
    smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  simp [apply_ite (algebraMap ℚ K),mul_ite,mul_comm]

variable [Fintype ι] [Fintype κ]

def descendBlow (l : List (α × Fin d × Fin d)) : α → Matrix (Fin d) (Fin d) ℚ :=
  let z := descend (blowBase d B) (blowCoeffs d A) (fun i => M i.1 i.2.1 i.2.2) l
  fun i => .of fun a b => (z (i,a,b) : ℚ)

theorem descendBlow_bound (l : List (α × Fin d × Fin d)) (all : ∀ i, i ∈ l)
    (i : α) (a b : Fin d) :
    ∃ t : ℕ, t ≤ Fintype.card κ * d ∧ descendBlow B A M l i a b = (t : ℚ) := by
  have h := (rank_descent (blowBase d B) (blowCoeffs d A)
    (fun j => M j.1 j.2.1 j.2.2) l all).1 (i,a,b)
  rw [Fintype.card_prod,Fintype.card_fin] at h
  exact ⟨_,h,rfl⟩

theorem blow_descent (l : List (α × Fin d × Fin d)) (all : ∀ i, i ∈ l) :
    (blow (B.map (algebraMap ℚ K)) (fun i => (A i).map (algebraMap ℚ K)) M).rank ≤
      (blow B A (descendBlow B A M l)).rank := by
  have h := (rank_descent (blowBase d B) (blowCoeffs d A)
    (fun j => M j.1 j.2.1 j.2.2) l all).2
  have eq : blow B A (descendBlow B A M l) =
      affine ℚ (blowBase d B) (blowCoeffs d A)
        (fun j => descendBlow B A M l j.1 j.2.1 j.2.2) := by
    simpa using blow_as_affine B A (descendBlow B A M l)
  rw [blow_as_affine,eq]
  exact h

end Rigidity.E3.PC
