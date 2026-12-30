import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicVariables

/-! Lagrange interpolation along a cyclic orbit. The inner variable
records the orbit index, while the outer variable is available for the
cyclic shift. -/
noncomputable section
open Finset MvPolynomial
namespace Rigidity.E3.PC
variable {K : Type*} [Field K] {d : ℕ}

/-- Interpolate the data f at the successive powers of ζ. -/
def interp (ζ : K) (f : Fin d → K) (z : MvPolynomial Bool K) : MvPolynomial Bool K :=
  ∑ i, C (f i) * ∏ j ∈ univ.erase i,
    (z - C (ζ ^ j.val)) * C ((ζ ^ i.val - ζ ^ j.val)⁻¹)

@[simp] theorem interp_zero (ζ : K) (z : MvPolynomial Bool K) :
    interp ζ (0 : Fin d → K) z = 0 := by simp [interp]

theorem interp_add (ζ : K) (f g : Fin d → K) (z : MvPolynomial Bool K) :
    interp ζ (fun i => f i + g i) z = interp ζ f z + interp ζ g z := by
  simp only [interp,map_add,add_mul,sum_add_distrib]

theorem interp_smul (ζ c : K) (f : Fin d → K) (z : MvPolynomial Bool K) :
    interp ζ (fun i => c * f i) z = C c * interp ζ f z := by
  simp only [interp,map_mul,mul_sum,mul_assoc]

theorem interp_smul' (ζ c : K) (f : Fin d → K) (z : MvPolynomial Bool K) :
    interp ζ (c • f) z = c • interp ζ f z := by
  rw [Algebra.smul_def c (interp ζ f z),algebraMap_eq]
  exact interp_smul ζ c f z

theorem interp_deg (ζ : K) (f : Fin d → K) (i : Fin d) :
    (interp ζ f (C (ζ ^ i.val) * X false)).totalDegree ≤ d-1 := by
  have lin : (C (ζ ^ i.val) * X false).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  unfold interp
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  apply le_trans (b := ∑ _k ∈ univ.erase j, (1 : ℕ))
  · apply sum_le_sum
    intro k _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,add_zero]
    exact (totalDegree_sub _ _).trans (max_le lin (by rw [totalDegree_C]; exact Nat.zero_le _))
  simp

theorem interp_one {ζ : K} (hz : IsPrimitiveRoot ζ d) (f : Fin d → K) (i : Fin d) :
    eval (fun _ => (1 : K)) (interp ζ f (C (ζ ^ i.val) * X false)) = f i := by
  simp only [interp,map_sum,map_mul,map_prod,map_sub,eval_C,eval_X,mul_one]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · suffices h : (∏ j ∈ univ.erase i,
        (ζ ^ i.val - ζ ^ j.val) * (ζ ^ i.val - ζ ^ j.val)⁻¹) = 1 by rw [h,mul_one]
    apply prod_eq_one
    intro j hj
    exact mul_inv_cancel₀ (sub_ne_zero.mpr fun e =>
      (mem_erase.mp hj).1 (Fin.ext (hz.pow_inj i.isLt j.isLt e).symm))
  intro j _ ne
  rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ i⟩) (by rw [sub_self,zero_mul]),mul_zero]

/-- Evaluation of a shifted interpolant agrees with the corresponding
iterate of the coefficient-field automorphism. -/
theorem interp_twist (ζ : K) [NeZero ζ] (f : Fin d → K) (i : Fin d) :
    aeval (params K) (interp ζ f (C (ζ ^ i.val) * X false)) =
      (τ ζ)^[i.val] (aeval (params K) (interp ζ f (X false))) := by
  let φ := (τ ζ).toRingHom ^ i.val
  have eq : ⇑φ = (τ ζ)^[i.val] := RingHom.coe_pow _ _
  have const (c : K) : φ (RatFunc.C (RatFunc.C c)) = RatFunc.C (RatFunc.C c) := by
    rw [eq,iterate_τ_C_C]
  have inner : φ (RatFunc.C (RatFunc.X : L K)) =
      RatFunc.C (RatFunc.C ζ) ^ i.val * RatFunc.C (RatFunc.X : L K) := by
    rw [eq,iterate_τ_C_X]
  rw [← eq]
  simp only [interp,map_sum,map_mul,map_prod,map_sub,params_aeval_C,aeval_X,params_false,
    const,inner,map_pow]

end Rigidity.E3.PC
