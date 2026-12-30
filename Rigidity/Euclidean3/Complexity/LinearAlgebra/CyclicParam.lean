import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicDeform
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicInv

/-! A rational-polynomial parameterization of the cyclic interpolation
candidate. Specializing the parameter to a primitive root recovers the
field-valued construction. -/

noncomputable section
open Finset Matrix MvPolynomial

namespace Rigidity.E3.PC
variable {α R S K : Type} {d : ℕ} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  [Field K] [CharZero K]

def paramCandidate (N : α → Matrix (Fin d) (Fin d) ℚ) (x : Bool → ℕ) (z : R) (l : α) :
    Matrix (Fin d) (Fin d) R :=
  .of fun i j => (if i < j then (x true : R) else 1) *
    ∑ a : Fin d, algebraMap ℚ R (N l a (a + (j-i))) *
      ∏ b ∈ univ.erase a, (z ^ i.val * (x false : R) - z ^ b.val) * invDiff d a b z

lemma map_paramCandidate (φ : R →ₐ[ℚ] S) (N : α → Matrix (Fin d) (Fin d) ℚ)
    (x : Bool → ℕ) (z : R) (l : α) :
    (paramCandidate N x z l).map φ = paramCandidate N x (φ z) l := by
  ext i j
  simp only [paramCandidate, Matrix.map_apply, Matrix.of_apply, map_mul, map_sum, map_prod,
    map_sub, map_natCast, map_pow, AlgHom.commutes, map_invDiff, apply_ite φ, map_one]

variable (N : α → Matrix (Fin d) (Fin d) ℚ) (x : Bool → ℕ)

lemma paramCandidate_eq {ζ : K} (hz : IsPrimitiveRoot ζ d) (l : α) :
    paramCandidate N x ζ l = candidate ζ (fun i => (N i).map (algebraMap ℚ K)) x l := by
  ext i j
  simp only [paramCandidate, candidate, curve, Matrix.map_apply, Matrix.of_apply,
    interp, diagonal, map_mul, map_prod, map_sum, map_sub, eval_X, eval_C, apply_ite, map_one]
  congr 1
  apply sum_congr rfl
  intro a _
  congr 1
  apply prod_congr rfl
  intro b hb
  rw [invDiff_eq hz (mem_erase.mp hb).1.symm]

private lemma totalDegree_nat (m : ℕ) :
    ((m : MvPolynomial Unit ℚ)).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial Unit ℚ), totalDegree_C]

lemma paramCandidate_deg (l : α) (i j : Fin d) :
    (paramCandidate N x (X () : MvPolynomial Unit ℚ) l i j).totalDegree ≤
      d * (d + (d + 2*d*d)) := by
  rw [paramCandidate, Matrix.of_apply]
  apply (totalDegree_mul _ _).trans
  have leading : (if i < j then (x true : MvPolynomial Unit ℚ) else 1).totalDegree = 0 := by
    split <;> simp [totalDegree_nat]
  rw [leading, zero_add]
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul _ _).trans
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  apply (totalDegree_finset_prod _ _).trans
  apply le_trans (b := ∑ _b ∈ univ.erase a, (d + (d + 2*d*d)))
  · apply sum_le_sum
    intro b _
    apply (totalDegree_mul _ _).trans
    refine Nat.add_le_add ((totalDegree_sub _ _).trans (max_le ?_ ?_)) (invDiff_deg d a b)
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X_pow, totalDegree_nat, add_zero]
      exact i.isLt.le
    · rw [totalDegree_X_pow]
      exact b.isLt.le
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_erase_le.trans (by simp))

/-- A single matrix over the rational polynomial ring specializes to the
candidate in any characteristic-zero field containing the primitive root. -/
lemma aeval_paramCandidate {ζ : K} (hz : IsPrimitiveRoot ζ d) (l : α) :
    (paramCandidate N x (X () : MvPolynomial Unit ℚ) l).map (aeval fun _ => ζ) =
      candidate ζ (fun i => (N i).map (algebraMap ℚ K)) x l := by
  rw [map_paramCandidate, aeval_X, paramCandidate_eq N x hz]

end Rigidity.E3.PC
