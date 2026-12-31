module

public import Mathlib.Algebra.Order.Star.Real
public import Rigidity.Euclidean3.Elimination.StarStress

@[expose] public section

/-! Section 8. A rank-one variation against a positive semidefinite
stress. The reciprocal homogeneous scales are applied to the vectors
in the quadratic form, leaving the stress in its affine coordinates. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n} {c h : Fin n → ℝ} {d : Config n 4}

lemma affine_row (s : Stress G V p M) (x : Point 4) (i : Fin n) :
    ∑ j, M i j * (homogenize p 1 j ⬝ᵥ x) = 0 := by
  have aff : AffineValues V p (fun j => homogenize p 1 j ⬝ᵥ x) := by
    refine ⟨x 0,fun k => x k.succ,fun j _ => ?_⟩
    simp [dotProduct,Fin.sum_univ_succ]
  exact congrFun (aff.shared M s) i

lemma stress_sum (s : Stress G V p M) (d : Config n 4) :
    ∑ i, ∑ j, M i j * sigma (homogenize p 1) d i j = 0 := by
  let f := fun i j => M i j * (homogenize p 1 j ⬝ᵥ d i)
  have e (i j) : M i j * sigma (homogenize p 1) d i j = f j i + f i j := by
    rw [sigma,mul_add]
    simp only [f,s.symm.apply i j]
  have z : ∑ i, ∑ j, f i j = 0 := sum_eq_zero fun i _ => affine_row s (d i) i
  simp_rw [e,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i),z,add_zero]

lemma stress_kernel (s : Stress G V p M) (pos : M.PosSemidef)
    (eq : ∀ i ∈ V, ∀ j ∈ V, i = j ∨ G.Adj i j →
      sigma (homogenize p 1) d i j + 2 * h i * h j = 0) :
    M *ᵥ h = 0 := by
  have term (i j) : M i j * sigma (homogenize p 1) d i j =
      -2 * (h i * (M i j * h j)) := by
    by_cases z : M i j = 0
    · simp [z]
    obtain ⟨hi,hj,k⟩ := s.support i j z
    linear_combination M i j * eq i hi j hj k
  have a := stress_sum s d
  simp_rw [term,← mul_sum] at a
  apply (pos.dotProduct_mulVec_zero_iff (x := h)).mp
  rw [star_trivial]
  exact (mul_eq_zero.mp a).resolve_left (by norm_num)

theorem vanish (hp : AlgebraicGeneric p) (s : Stress G V p M) (pos : M.PosSemidef)
    (rk : M.rank = V.card - 4) (nz : ∀ i, c i ≠ 0)
    (ws : W ⊆ V) (size : 4 ≤ W.card) (z : ∀ i ∈ W, h i = 0)
    (eq : ∀ i ∈ V, ∀ j ∈ V, i = j ∨ G.Adj i j →
      sigma (homogenize p c) d i j + 2 * h i * h j = 0) :
    ∀ i ∈ V, h i = 0 := by
  let x := fun i => h i / c i
  let u := fun i => (c i)⁻¹ • d i
  have rel (i) : homogenize p c i = c i • homogenize p 1 i := by
    change c i • (Fin.cons 1 (p i) : Point 4) = c i • ((1 : Fin n → ℝ) i • _)
    simp
  have ker : M *ᵥ x = 0 := by
    apply stress_kernel (d := u) s pos
    intro i hi j hj adj
    have a := eq i hi j hj adj
    rw [sigma,rel i,rel j,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at a
    simp only [sigma,u,x,dotProduct_smul,smul_eq_mul]
    field_simp [nz i,nz j]
    linear_combination a
  have aff : AffineValues V p x := affine_range.mp (by
    rw [← s.kernel_eq hp (size.trans (card_le_card ws)) rk]
    exact LinearMap.mem_ker.mpr ker)
  intro i hi
  have a := affine_vanish hp ws size aff (fun j hj => by simp [x,z j hj]) i hi
  exact (div_eq_zero_iff.mp a).resolve_right (nz i)

end Rigidity.E3.Mirror
