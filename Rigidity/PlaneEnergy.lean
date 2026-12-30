import Rigidity.PlaneFlow
open Matrix Function Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n}

def flowForm (w : Edge G → ℝ) : StressForm G where
  toFun r := ∑ f, w f * r f
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm]

def Circulation (w : Edge G → ℝ) := ∀ a, ∑ f, w f * delta a f = 0

lemma flow_laplace (w : Edge G → ℝ) (x v a : Fin n → ℝ) :
    laplace (flowForm w) 2 x v a = ∑ f, w f * delta v f * delta a f := by
  simp [laplace,flowForm,mul_assoc]

theorem energy_kernel (e : Edge G) (x : Fin n → ℝ) (w : Edge G → ℝ)
    (ne : delta x e ≠ 0) (pos : ∀ f, f ≠ e → 0 < w f)
    (bal : Circulation (fun f => w f * delta x f)) :
    LinearMap.ker (stressOp (flowForm w) 2 x) = LinearMap.range (trivialModes G x) := by
  ext v
  rw [modes_iff,LinearMap.mem_ker]
  constructor
  · intro hv
    let c := delta v e / delta x e
    let u := v - c • x
    have du (f : Edge G) : delta u f = delta v f - c * delta x f := by
      simp [u,delta]; ring
    have ue : delta u e = 0 := by rw [du]; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ne).symm
    have z : laplace (flowForm w) 2 x v u = 0 := LinearMap.congr_fun hv u
    rw [flow_laplace] at z
    have energy : ∑ f, w f * (delta u f)^2 = 0 := by
      calc
        _ = ∑ f, (w f * delta v f * delta u f - c * (w f * delta x f * delta u f)) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [du]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,z,bal u]; ring
    have nn (f : Edge G) (_ : f ∈ Finset.univ) : 0 ≤ w f * (delta u f)^2 := by
      by_cases h : f = e
      · simp [h,ue]
      exact mul_nonneg (pos f h).le (sq_nonneg _)
    refine ⟨c,fun f => sub_eq_zero.mp ?_⟩
    rw [← du]
    by_cases h : f = e
    · rwa [h]
    have q := (Finset.sum_eq_zero_iff_of_nonneg nn).mp energy f (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp q).resolve_left (pos f h).ne')
  · rintro ⟨c,he⟩
    apply LinearMap.ext
    intro a
    change laplace (flowForm w) 2 x v a = 0
    rw [flow_laplace]
    calc
      _ = c * ∑ f, w f * delta x f * delta a f := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        rw [he]; ring
      _ = 0 := by rw [bal a,mul_zero]

theorem formal_of_kernel (hc : ForestCircuit G 2) (e : Edge G) (x : Fin n → ℝ)
    (w : Edge G → ℝ) (nz : ∀ f : Edge G, delta x f ≠ 0)
    (bal : Circulation (fun f => w f * delta x f))
    (ker : LinearMap.ker (stressOp (flowForm w) 2 x) = LinearMap.range (trivialModes G x)) :
    FormalWitness G := by
  have rank : stressRank (flowForm w) 2 x = n - cc G - 1 := by
    have h := (stressOp (flowForm w) 2 x).finrank_range_add_finrank_ker
    rw [ker,modes_rank x e (nz e),Module.finrank_pi,Fintype.card_fin] at h
    unfold stressRank
    omega
  obtain ⟨a,v,h⟩ := tests_of_rank rank
  let g := fun i : Slot G 2 => if i.2 = 0 then w i.1 * delta x i.1 else 0
  let b : Config n 2 := fun i _ => x i
  have hg : Balanced g := by
    intro u
    simpa [rate,Fin.sum_univ_two,g,diff,delta,axis] using bal (axis u 0)
  apply formal_of_flow hc e g hg b a v
  let d := ∏ f : Edge G, delta x f
  have mat : flowMatrix g b a v = d • stressTest (flowForm w) 2 x a v := by
    ext i j
    simp only [flowMatrix,of_apply,Matrix.smul_apply,stressTest,flow_laplace,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    unfold d
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    change (∏ l ∈ Finset.univ.erase f, delta x l) * (w f * delta x f) *
      delta (v j) f * delta (a i) f = _
    ring
  rw [mat,h,det_smul,det_one,mul_one]
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => nz f)

theorem formal_of_positive_flow (hc : ForestCircuit G 2) (e : Edge G)
    (x : Fin n → ℝ) (f : Edge G → ℝ) (nz : ∀ i : Edge G, delta x i ≠ 0)
    (flow : Circulation f) (pos : ∀ i, i ≠ e → 0 < f i / delta x i) : FormalWitness G := by
  let w := fun i => f i / delta x i
  have bal : Circulation (fun i => w i * delta x i) := by
    have eq : (fun i => w i * delta x i) = f := funext fun i => div_mul_cancel₀ _ (nz i)
    rwa [eq]
  exact formal_of_kernel hc e x w nz bal (energy_kernel e x w (nz e) pos bal)
end Rigidity.Plane
