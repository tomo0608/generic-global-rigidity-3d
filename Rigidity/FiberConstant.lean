module

public import Rigidity.Arc
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

open scoped Classical
open Function Filter Topology Set
noncomputable section
namespace Rigidity
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem fiber_constant [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {g : E → H} {x : E} {D : E →L[ℝ] F}
    (hf : ContDiffAt ℝ 1 f x) (hd : HasFDerivAt f D x)
    (sur : Surjective D)
    (reg : ∀ᶠ y in 𝓝 x, ∃ (A : E →L[ℝ] F) (B : E →L[ℝ] H),
      HasFDerivAt f A y ∧ HasFDerivAt g B y ∧ ∀ v, A v = 0 → B v = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x → g y = g x := by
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
  let K := LinearMap.ker D.toLinearMap
  let l := fun u : K => A x + (u : E)
  have cl : ContDiff ℝ 1 l := contDiff_const.add K.subtypeL.contDiff
  have l0 : l 0 = A x := by simp [l]
  have tl : Tendsto l (𝓝 0) (𝓝 (A x)) := l0 ▸ cl.continuous.continuousAt.tendsto
  let c := b ∘ l
  have c0 : c 0 = x := by rw [show c 0 = b (l 0) from rfl,l0]; exact ha.localInverse_apply_image
  have tc : Tendsto c (𝓝 0) (𝓝 x) := ha.localInverse_tendsto.comp tl
  have eq : f ∘ c =ᶠ[𝓝 0] fun _ => f x := by
    filter_upwards [tl.eventually ha.eventually_right_inverse] with u ht
    have e : A (c u) = l u := ht
    have z := congrArg D e
    have hu : D u = 0 := u.property
    simp only [A,l,map_add,map_sub,dr,hu,add_zero,add_sub_cancel_right] at z
    exact z
  have h : ∀ᶠ t in 𝓝 (0:K), HasFDerivAt (g ∘ c) (0 : K →L[ℝ] H) t := by
    have cb : ContDiffAt ℝ 1 b (A x) := ca.to_localInverse da one_ne_zero
    filter_upwards [tc.eventually reg,tl.eventually (cb.eventually (by simp)),eventually_eventually_nhds.mpr eq]
      with t hr hb he
    obtain ⟨P,Q,hp,hq,hker⟩ := hr
    have dt : DifferentiableAt ℝ c t := (hb.differentiableAt one_ne_zero).comp t
      (cl.differentiable one_ne_zero t)
    have z := (hp.comp t dt.hasFDerivAt).unique
      ((hasFDerivAt_const (f x) t (𝕜 := ℝ)).congr_of_eventuallyEq he)
    have ze : Q.comp (fderiv ℝ c t) = 0 := by
      ext v
      exact hker _ (DFunLike.congr_fun z v)
    rw [← ze]
    exact hq.comp t dt.hasFDerivAt
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  have const (u : K) (hu : ‖u‖ < r) : g (c u) = g x := by
    have hD (t : K) (ht : t ∈ Metric.ball (0:K) r) :
        HasFDerivAt (g ∘ c) (0 : K →L[ℝ] H) t := sub ht
    have a := (convex_ball (0:K) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := g ∘ c) (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [fderivWithin_of_isOpen Metric.isOpen_ball ht,(hD t ht).fderiv])
      (show u ∈ Metric.ball (0:K) r by simpa using hu) (Metric.mem_ball_self hr)
    simpa only [comp_apply,c0] using a
  filter_upwards [ha.eventually_left_inverse,ca.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (A x) hr)] with y hy hm fy
  have dz : D (A y - A x) = 0 := by simp [A,dr,fy]
  let u : K := ⟨A y - A x,dz⟩
  have hu : ‖u‖ < r := by
    change ‖A y - A x‖ < r
    rw [← dist_eq_norm]; exact hm
  have cy : c u = y := by
    change b (A x + (A y - A x)) = y
    rw [add_sub_cancel]
    exact hy
  exact cy ▸ const u hu

variable {n : ℕ} {G A : Graph n} {p : ℝ}

theorem component_measurements (hn : 3 ≤ n) (hp : 1 < p)
    (le : A ≤ G) (size : ec A = 2*n-3) (bad : ¬ Packs G 2)
    {S : Set (Config n 2)} (conn : IsPreconnected S)
    (regular : ∀ z ∈ S, IndependentAt A p z)
    (level : ∀ a ∈ S, ∀ b ∈ S, measurements A p a = measurements A p b)
    {x y : Config n 2} (hx : x ∈ S) (hy : y ∈ S) :
    measurements G p x = measurements G p y := by
  apply conn.induction₂ (fun a b => measurements G p a = measurements G p b) _
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
  intro a ha
  have ia := regular a ha
  have hz : p ≠ 0 := by linarith
  have sur : Surjective (derivAll A p a) := by
    intro v
    obtain ⟨w,hw⟩ := fullRows_iff_surjective.mp ia (fun e => v e / p)
    refine ⟨w,?_⟩
    funext e
    rw [deriv_apply,hw]
    exact mul_div_cancel₀ _ hz
  have loc : ∀ᶠ b in 𝓝 a, measurements A p b = measurements A p a →
      measurements G p b = measurements G p a := by
    apply fiber_constant (all_smooth (G := A) (x := a) hp) (all_strict hp).hasFDerivAt sur
    filter_upwards [independent_open hp ia] with b ib
    have sp : Spans A G p b := by
      apply spans_of_rank le
      rw [independent_rank.mp ib,size]
      exact plane_bound_no_packing hn bad p b
    refine ⟨_,_,(all_strict hp).hasFDerivAt,(all_strict hp).hasFDerivAt,?_⟩
    intro v hv
    have z : ∀ e, rate (weights A p b) v e = 0 := by
      intro e
      have eq : derivAll A p b v e = 0 := congrFun hv e
      rw [deriv_apply] at eq
      exact (mul_eq_zero.mp eq).resolve_left hz
    ext e
    rw [deriv_apply,sp v z e,mul_zero]; rfl
  filter_upwards [loc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb bs
  exact (hb (level b bs a ha)).symm
end Rigidity
