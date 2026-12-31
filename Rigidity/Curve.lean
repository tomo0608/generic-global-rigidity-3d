module

public import Rigidity.Rank
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

open Function Filter Topology Set
noncomputable section
namespace Rigidity
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma flat_curve {g : ℝ → H} (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g 0 t) :
    ∀ᶠ t in 𝓝 (0:ℝ), g t = g 0 := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  apply (convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) _ _ ht
    (Metric.mem_ball_self hr)
  · exact fun a ha => (show HasDerivAt g 0 a from sub ha).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [fderivWithin_of_isOpen Metric.isOpen_ball ha,
      (show HasDerivAt g 0 a from sub ha).hasFDerivAt.fderiv]
    ext; simp

theorem fiber_curve [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {g : E → H} {x u : E} {D : E →L[ℝ] F}
    (hf : ContDiffAt ℝ 1 f x) (hd : HasFDerivAt f D x)
    (sur : Surjective D) (hu : D u = 0)
    (reg : ∀ᶠ y in 𝓝 x, ∃ (A : E →L[ℝ] F) (B : E →L[ℝ] H),
      HasFDerivAt f A y ∧ HasFDerivAt g B y ∧ ∀ v, A v = 0 → B v = 0) :
    ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c u 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), g (c t) = g x := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨L,hl⟩ := LinearMap.exists_rightInverse_of_surjective D.toLinearMap
    (LinearMap.range_eq_top.mpr sur)
  let R := L.toContinuousLinearMap
  have dr (z) : D (R z) = z := LinearMap.congr_fun hl z
  let A := fun y => R (f y) + y - R (D y)
  have da : HasFDerivAt A (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have h := (((R.hasFDerivAt).comp x hd).add (hasFDerivAt_id x)).sub
      (R.comp D).hasFDerivAt
    rw [add_sub_cancel_left] at h
    exact h
  have ca : ContDiffAt ℝ 1 A x :=
    ((R.contDiff.contDiffAt.comp x hf).add contDiffAt_id).sub (R.comp D).contDiff.contDiffAt
  have ha := ca.hasStrictFDerivAt' da one_ne_zero
  let b := ca.localInverse da one_ne_zero
  let l := fun t : ℝ => A x + t • u
  have dl : HasDerivAt l u 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (A x))
  have l0 : l 0 = A x := by simp [l]
  have tl : Tendsto l (𝓝 0) (𝓝 (A x)) := l0 ▸ dl.continuousAt.tendsto
  let c := b ∘ l
  have c0 : c 0 = x := by rw [show c 0 = b (l 0) from rfl,l0]; exact ha.localInverse_apply_image
  have dc : HasDerivAt c u 0 := by
    have db : HasFDerivAt b (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (l 0) := by
      rw [l0]; exact ha.to_localInverse.hasFDerivAt
    exact db.comp_hasDerivAt 0 dl
  refine ⟨c,c0,dc,?_⟩
  have tc : Tendsto c (𝓝 0) (𝓝 x) := c0 ▸ dc.continuousAt.tendsto
  have eq : f ∘ c =ᶠ[𝓝 0] fun _ => f x := by
    filter_upwards [tl.eventually ha.eventually_right_inverse] with t ht
    have e : A (c t) = l t := ht
    have z := congrArg D e
    simp only [A,l,map_add,map_sub,dr,map_smul,hu,smul_zero,add_zero,add_sub_cancel_right] at z
    exact z
  have h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (g ∘ c) 0 t := by
    have cb : ContDiffAt ℝ 1 b (A x) := ca.to_localInverse da one_ne_zero
    filter_upwards [tc.eventually reg,tl.eventually (cb.eventually (by simp)),eventually_eventually_nhds.mpr eq]
      with t hr hb he
    obtain ⟨P,Q,hp,hq,hker⟩ := hr
    have dt : DifferentiableAt ℝ c t := (hb.differentiableAt one_ne_zero).comp t
      (show DifferentiableAt ℝ l t by unfold l; fun_prop)
    have z := (hp.comp_hasDerivAt t dt.hasDerivAt).unique
      ((hasDerivAt_const t (f x)).congr_of_eventuallyEq he)
    exact (hker _ z) ▸ (hq.comp_hasDerivAt t dt.hasDerivAt)
  simpa only [Function.comp_apply,c0] using flat_curve h
end Rigidity
