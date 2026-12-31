module

public import Rigidity.Euclidean3.Geometry.FiveForms

@[expose] public section

/-! A common linear factor for the five-point residuals. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
namespace Five
variable {U : Space} {A : Tuple →ₗ[ℝ] Mat4} {C : Tuple →ₗ[ℝ] Point 4}

lemma annihilator (v u z : Point 4) (vz : z ⬝ᵥ v = 1) (uz : z ⬝ᵥ u = 0) (nz : u ≠ 0) :
    ∃ w : Point 4, w ⬝ᵥ v = 0 ∧ w ⬝ᵥ u ≠ 0 := by
  refine ⟨u - (u ⬝ᵥ v) • z,?_,?_⟩
  · rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,vz,mul_one,sub_self]
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,uz,mul_zero,sub_zero]
  exact fun h => nz (Four.dot_self_zero h)

lemma on_hyperplane (prop : Proportional U A C) {q r} (hq : q ∈ U) (hr : r ∈ U)
    {w : Point 4} (wq : w ⬝ᵥ C q = 0) (wr : w ⬝ᵥ C r ≠ 0)
    (y : Point 4) (yq : y ⬝ᵥ C q = 0) : quadratic (A q) y = 0 := by
  have van (x : Point 4) (hx : x ⬝ᵥ C q = 0) (nz : x ⬝ᵥ C r ≠ 0) : quadratic (A q) x = 0 := by
    have e := prop x q hq r hr
    rw [hx,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right nz
  by_cases h : y ⬝ᵥ C r = 0
  · have a := van (y+w) (by rw [add_dotProduct,yq,wq,add_zero])
      (by rw [add_dotProduct,h,zero_add]; exact wr)
    have b := van (y-w) (by rw [sub_dotProduct,yq,wq,sub_zero])
      (by rw [sub_dotProduct,h,zero_sub]; exact neg_ne_zero.mpr wr)
    have c := van w wq wr
    simp only [quadratic,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
      dotProduct_sub] at a b c ⊢
    linarith
  exact van _ yq h

lemma factor (B : Mat4) (v z : Point 4) (vz : z ⬝ᵥ v = 1)
    (h : ∀ y, y ⬝ᵥ v = 0 → quadratic B y = 0) :
    ∃ d : Point 4, ∀ y, quadratic B y = (y ⬝ᵥ v) * (d ⬝ᵥ y) := by
  refine ⟨B *ᵥ z + Bᵀ *ᵥ z - quadratic B z • v,fun y => ?_⟩
  have van := h (y - (y ⬝ᵥ v) • z) (by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,vz,mul_one,sub_self])
  simp only [quadratic,mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul] at van
  rw [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,mulVec_transpose,← dotProduct_mulVec,
    dotProduct_comm (B *ᵥ z) y,dotProduct_comm v y]
  unfold quadratic
  linear_combination van

lemma outer_apply (v d x : Point 4) : vecMulVec v d *ᵥ x = (d ⬝ᵥ x) • v := by
  funext i
  simp only [mulVec,vecMulVec_apply,dotProduct,Pi.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intros
  ring

lemma common_factor (prop : Proportional U A C) {q} (hq : q ∈ U) (nz : C q ≠ 0)
    (dir : ∀ z, ∃ r ∈ U, C r ≠ 0 ∧ z ⬝ᵥ C r = 0) :
    ∃ d : Point 4, ∀ r ∈ U, (A r - vecMulVec (C r) d)ᵀ = -(A r - vecMulVec (C r) d) := by
  let z := (C q ⬝ᵥ C q)⁻¹ • C q
  have zq : z ⬝ᵥ C q = 1 := by
    rw [show z = _ from rfl,smul_dotProduct,smul_eq_mul,inv_mul_cancel₀
      (show C q ⬝ᵥ C q ≠ 0 from fun h => nz (Four.dot_self_zero h))]
  obtain ⟨r,hr,rnz,rz⟩ := dir z
  obtain ⟨w,wq,wr⟩ := annihilator _ _ _ zq rz rnz
  obtain ⟨d,hd⟩ := factor (A q) (C q) z zq (on_hyperplane prop hq hr wq wr)
  refine ⟨d,fun t ht => skew_of_quadratic (vanish_on_dense _ nz _ ?_)⟩
  intro y ne
  have rel := prop y t ht q hq
  rw [hd] at rel
  rw [quadratic,sub_mulVec,outer_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  apply mul_right_cancel₀ ne
  unfold quadratic at rel
  linear_combination rel

lemma decomposition {p : Tuple} {o : Fin 5}
    (fit : ∀ q, Fits (univ.erase o) p q (A q))
    (prop : Proportional U A (residual p o A)) (dim : 8 ≤ Module.finrank ℝ U)
    {q} (hq : q ∈ U) (nz : residual p o A q ≠ 0) :
    ∃ t : Fin 5 → ℝ, ∀ r ∈ U, ∃ K : Mat4, Kᵀ = -K ∧
      ∀ i, r i = K *ᵥ p i + t i • residual p o A r := by
  obtain ⟨d,hd⟩ := common_factor prop hq nz (residual_direction fit prop dim hq nz)
  refine ⟨fun i => if i = o then d ⬝ᵥ p i + 1 else d ⬝ᵥ p i,fun r hr =>
    ⟨_,hd r hr,fun i => ?_⟩⟩
  rw [sub_mulVec,outer_apply]
  dsimp only
  by_cases eq : i = o
  · subst i
    rw [if_pos rfl,add_smul,one_smul]
    change r o = A r *ᵥ p o - _ + (_ + (r o - A r *ᵥ p o))
    abel
  rw [if_neg eq,sub_add_cancel,fit r i (mem_erase.mpr ⟨eq,mem_univ _⟩)]

end Five
end Rigidity.E3
