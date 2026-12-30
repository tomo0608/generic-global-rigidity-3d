import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicInterpolation
import Mathlib.Algebra.GeomSum

/-! A rational polynomial for the inverse differences of a cyclic orbit.
The double geometric sum avoids root-dependent denominators in the
interpolation formula. -/
noncomputable section
open Finset MvPolynomial
namespace Rigidity.E3.PC
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- At a primitive root, this represents the inverse of the difference of
the i-th and j-th powers for distinct indices. -/
def invDiff (d : ℕ) (i j : Fin d) (z : R) : R :=
  algebraMap ℚ R (1 / (d : ℚ)) * z^(d-i.val) *
    ∑ s ∈ range d, ∑ l ∈ range s, (z^(j.val + (d-i.val)))^l

theorem map_invDiff (φ : R →ₐ[ℚ] S) (d : ℕ) (i j : Fin d) (z : R) :
    φ (invDiff d i j z) = invDiff d i j (φ z) := by
  simp only [invDiff,map_mul,map_pow,map_sum,φ.commutes]

omit [CharZero K] in
private theorem double_geom_sum {q : K} (ne : q ≠ 1) (hd : q ^ d = 1) :
    (1-q) * (∑ s ∈ range d, ∑ l ∈ range s, q^l) = (d : K) := by
  have z : ∑ s ∈ range d, q^s = 0 := by
    have e := mul_geom_sum q d
    rw [hd,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  rw [mul_sum]
  simp only [mul_neg_geom_sum,sum_sub_distrib,z,sub_zero,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem invDiff_eq {ζ : K} (hz : IsPrimitiveRoot ζ d) {i j : Fin d} (h : i ≠ j) :
    invDiff d i j ζ = (ζ^i.val - ζ^j.val)⁻¹ := by
  let q := ζ^(j.val + (d-i.val))
  have hi : ζ^i.val * ζ^(d-i.val) = 1 := by
    rw [← pow_add,Nat.add_sub_of_le i.isLt.le,hz.pow_eq_one]
  have hj : ζ^j.val * ζ^(d-i.val) = q := (pow_add _ _ _).symm
  have ne : q ≠ 1 := by
    intro e
    have nz : ζ^(d-i.val) ≠ 0 := right_ne_zero_of_mul (hi.trans_ne one_ne_zero)
    exact h (Fin.ext (hz.pow_inj i.isLt j.isLt
      (mul_right_cancel₀ nz (hi.trans (hj.trans e).symm))))
  have hd : q ^ d = 1 := by
    rw [show q = _ from rfl,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have dn : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt i.isLt)
  apply eq_inv_of_mul_eq_one_right
  unfold invDiff
  rw [map_div₀,map_one,map_natCast,← mul_assoc,mul_left_comm,sub_mul,hi,hj,
    mul_assoc,double_geom_sum ne hd,one_div,inv_mul_cancel₀ dn]

theorem invDiff_deg_le {σ : Type*} (d : ℕ) (i j : Fin d)
    (z : MvPolynomial σ R) (hz : z.totalDegree ≤ 1) :
    (invDiff d i j z).totalDegree ≤ d + 2*d*d := by
  unfold invDiff
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply (totalDegree_mul _ _).trans
    rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial σ R),MvPolynomial.algebraMap_eq,
      totalDegree_C,zero_add]
    apply (totalDegree_pow _ _).trans
    exact (Nat.mul_le_mul_left _ hz).trans (by rw [mul_one]; exact Nat.sub_le _ _)
  apply totalDegree_finsetSum_le
  intro s hs
  apply totalDegree_finsetSum_le
  intro l hl
  rw [← pow_mul]
  apply (totalDegree_pow _ _).trans
  apply (Nat.mul_le_mul_left _ hz).trans
  rw [mul_one]
  exact Nat.mul_le_mul (by omega) ((mem_range.mp hl).trans (mem_range.mp hs)).le

theorem invDiff_deg (d : ℕ) (i j : Fin d) :
    (invDiff d i j (X () : MvPolynomial Unit ℚ)).totalDegree ≤ d + 2*d*d :=
  invDiff_deg_le _ _ _ _ (by rw [totalDegree_X])

theorem invDiff_aeval {ζ : K} (hz : IsPrimitiveRoot ζ d) {i j : Fin d} (h : i ≠ j) :
    aeval (fun _ : Unit => ζ) (invDiff d i j (X () : MvPolynomial Unit ℚ)) =
      (ζ^i.val - ζ^j.val)⁻¹ := by
  rw [map_invDiff,aeval_X,invDiff_eq hz h]

end Rigidity.E3.PC
