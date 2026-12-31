module

public import Rigidity.Euclidean3.Stress.PositiveStress

@[expose] public section

/-! At an algebraically independent argument every vector in the kernel
of a rational polynomial matrix extends to a global continuous section.
The section is obtained by clearing a Gram determinant. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {p : Config n 3} {ι κ : Type} [Fintype ι] [Fintype κ]

lemma kernel_section (hp : AlgebraicGeneric p) (A : Matrix ι κ (Four.Poly n 3))
    (x : κ → ℝ) (h : A.map (Four.evaluate p) *ᵥ x = 0) :
    ∃ y : Config n 3 → κ → ℝ, Continuous y ∧ y p = x ∧
      ∀ q, A.map (Four.evaluate q) *ᵥ y q = 0 := by
  let a := A.map (Four.evaluate p)
  obtain ⟨τ,f,inj,sp,ind⟩ := exists_linearIndependent' ℝ a.row
  letI : Fintype τ := Fintype.ofInjective f inj
  let B := A.submatrix f id
  let b := B.map (Four.evaluate p)
  let D := B * Bᵀ
  let T := D.det • (1 : Matrix κ κ (Four.Poly n 3)) - Bᵀ * D.adjugate * B
  let t := T.map (Four.evaluate p)
  have bt : B * T = 0 := by
    unfold T
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
      mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
    exact sub_self _
  have z : b * t = 0 := by
    rw [show b * t = (B * T).map (Four.evaluate p) from Matrix.map_mul.symm,bt,
      Matrix.map_zero _ (map_zero _)]
  have at0 : a * t = 0 := by
    ext i j
    have m : a.row i ∈ Submodule.span ℝ (Set.range (a.row ∘ f)) := by
      rw [sp]; exact Submodule.subset_span ⟨i,rfl⟩
    change a.row i ⬝ᵥ t.col j = 0
    generalize a.row i = w at m ⊢
    induction m using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k,rfl⟩ := hw
      exact congrArg (fun T : Matrix τ κ ℝ => T k j) z
    | zero => exact zero_dotProduct _
    | add u v _ _ l r => rw [add_dotProduct,l,r,add_zero]
    | smul c u _ l => rw [smul_dotProduct,l,smul_zero]
  have atz : A * T = 0 := by
    apply Matrix.ext; intro i j
    apply (show Function.Injective (Four.evaluate p) from hp)
    change ((A * T).map (Four.evaluate p)) i j = Four.evaluate p 0
    rw [Matrix.map_mul,map_zero]
    exact congrArg (fun m : Matrix ι κ ℝ => m i j) at0
  let d := Four.evaluate p D.det
  have nz : d ≠ 0 := by
    have li : Function.Injective bᵀ.mulVec := Matrix.mulVec_injective_iff.mpr ind
    have k := (Four.gram_inj _).mpr li
    rw [transpose_transpose] at k
    unfold d D
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map]
    exact k
  have bx : b *ᵥ x = 0 := funext fun i => congrFun h (f i)
  have val : t *ᵥ x = d • x := by
    have ld : (D.det • (1 : Matrix κ κ (Four.Poly n 3))).map (Four.evaluate p) =
        d • (1 : Matrix κ κ ℝ) := by
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply,d,smul_eq_mul,e]
    unfold t T
    rw [Matrix.map_sub _ (map_sub _),ld,Matrix.map_mul,sub_mulVec,smul_mulVec,
      one_mulVec,← mulVec_mulVec,bx,mulVec_zero,sub_zero]
  refine ⟨fun q => d⁻¹ • (T.map (Four.evaluate q) *ᵥ x),?_,?_,?_⟩
  · have cont : Continuous (fun q : Config n 3 => T.map (Four.evaluate q)) :=
      continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun q =>
        (Four.analytic_eval (T i j) q).continuousAt
    exact (continuous_const (y := d⁻¹)).smul (cont.matrix_mulVec continuous_const)
  · change d⁻¹ • (t *ᵥ x) = x
    rw [val,inv_smul_smul₀ nz]
  intro q
  rw [mulVec_smul,mulVec_mulVec,← Matrix.map_mul,atz,Matrix.map_zero _ (map_zero _),
    zero_mulVec,smul_zero]

end Rigidity.E3
