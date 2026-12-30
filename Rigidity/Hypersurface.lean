import Rigidity.PlaneSard
open Module Set Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace Rigidity

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem level_chart (dim : finrank ℝ E = finrank ℝ F + 1)
    {h : E → ℝ} {x : E} (ch : ContDiffAt ℝ 1 h x)
    (sur : Surjective (fderiv ℝ h x)) :
    ∃ c : F → E, ∀ᶠ y in 𝓝 x, h y = h x → ∃ t, c t = y ∧ DifferentiableAt ℝ c t := by
  letI := FiniteDimensional.complete ℝ E
  let D := fderiv ℝ h x
  have dh : HasFDerivAt h D x := (ch.differentiableAt le_rfl).hasFDerivAt
  obtain ⟨L,hl⟩ := LinearMap.exists_rightInverse_of_surjective D.toLinearMap
    (LinearMap.range_eq_top.mpr sur)
  let R := L.toContinuousLinearMap
  have dr (z) : D (R z) = z := LinearMap.congr_fun hl z
  let A := fun y => R (h y) + y - R (D y)
  have da : HasFDerivAt A (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have q := (R.hasFDerivAt.comp x dh |>.add (hasFDerivAt_id x)).sub (R.comp D).hasFDerivAt
    rw [add_sub_cancel_left] at q
    exact q
  have ca : ContDiffAt ℝ 1 A x :=
    ((R.contDiff.contDiffAt.comp x ch).add contDiffAt_id).sub (R.comp D).contDiff.contDiffAt
  have ha := ca.hasStrictFDerivAt' da le_rfl
  let b := ca.localInverse da le_rfl
  let K := LinearMap.ker D.toLinearMap
  have dk : finrank ℝ F = finrank ℝ K := by
    have q := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Surjective D.toLinearMap from sur),
      finrank_top,finrank_self] at q
    unfold K
    omega
  let B := ContinuousLinearEquiv.ofFinrankEq dk
  let l := fun t : F => A x + (B t : E)
  have dl : Differentiable ℝ l :=
    differentiable_const _ |>.add (K.subtypeL.differentiable.comp B.differentiable)
  have cb : ContDiffAt ℝ 1 b (A x) := ca.to_localInverse da le_rfl
  refine ⟨b ∘ l,?_⟩
  filter_upwards [ha.eventually_left_inverse,ca.continuousAt.tendsto.eventually
    (cb.eventually (by simp))] with y hy by' eq
  have z : D (A y - A x) = 0 := by simp [A,dr,eq]
  let k : K := ⟨A y - A x,z⟩
  have lk : l (B.symm k) = A y := by simp [l,k]
  refine ⟨B.symm k,?_,?_⟩
  · rw [comp_apply,lk]; exact hy
  · exact (show DifferentiableAt ℝ b (l (B.symm k)) by
      rw [lk]; exact by'.differentiableAt le_rfl).comp _ (dl _)

variable [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] in
theorem chart_critical_null {f : E → F} (df : Differentiable ℝ f) (c : F → E) :
    Measure.addHaar ((f ∘ c) '' {t | DifferentiableAt ℝ c t ∧
      ¬ Surjective (fderiv ℝ f (c t))}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fun t => (fderiv ℝ f (c t)).comp (fderiv ℝ c t))
  · intro t ht
    exact ((df _).hasFDerivAt.comp t ht.1.hasFDerivAt).hasFDerivWithinAt
  intro t ht
  by_contra nz
  let B := (fderiv ℝ f (c t)).comp (fderiv ℝ c t)
  let J := LinearMap.equivOfDetNeZero B.toLinearMap nz
  apply ht.2
  intro v
  obtain ⟨u,hu⟩ := J.surjective v
  exact ⟨fderiv ℝ c t u,hu⟩

def RegularZero (h : E → ℝ) (x : E) :=
  h x = 0 ∧ ContDiffAt ℝ 1 h x ∧ Surjective (fderiv ℝ h x)

theorem hypersurface_null (dim : finrank ℝ E = finrank ℝ F + 1)
    {f : E → F} (df : Differentiable ℝ f) (h : E → ℝ) :
    Measure.addHaar (f '' {x | RegularZero h x ∧ ¬ Surjective (fderiv ℝ f x)}) = 0 := by
  let I := {x | RegularZero h x}
  have localChart (x : I) : ∃ (c : F → E) (U : Set E), IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ U, h y = 0 → ∃ t, c t = y ∧ DifferentiableAt ℝ c t := by
    obtain ⟨c,hc⟩ := level_chart dim x.property.2.1 x.property.2.2
    obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp hc
    exact ⟨c,U,op,hx,fun y hy hz => sub hy (hz.trans x.property.1.symm)⟩
  choose c U op mem cover using localChart
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨T,ct,eq⟩ := TopologicalSpace.isOpen_iUnion_countable U op
  letI := ct.to_subtype
  apply measure_mono_null _ (measure_iUnion_null (fun i : T => chart_critical_null df (c i.val)))
  rintro _ ⟨x,⟨hx,crit⟩,rfl⟩
  have m : x ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  rw [← eq] at m
  obtain ⟨i,hi⟩ := mem_iUnion.mp m
  obtain ⟨it,hi⟩ := mem_iUnion.mp hi
  obtain ⟨t,ht,dt⟩ := cover i x hi hx.1
  exact mem_iUnion.mpr ⟨⟨i,it⟩,t,⟨dt,by rwa [ht]⟩,congrArg f ht⟩

theorem critical_null_of_cover {ι : Type} [Countable ι]
    (dim : finrank ℝ E = finrank ℝ F + 1) {f : E → F} (df : Differentiable ℝ f)
    (h : ι → E → ℝ) (cover : ∀ x, ¬ Surjective (fderiv ℝ f x) → ∃ i, RegularZero (h i) x) :
    Measure.addHaar (f '' {x | ¬ Surjective (fderiv ℝ f x)}) = 0 := by
  apply measure_mono_null _ (measure_iUnion_null (fun i => hypersurface_null dim df (h i)))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := cover x hx
  exact mem_iUnion.mpr ⟨i,x,⟨hi,hx⟩,rfl⟩
end Rigidity
