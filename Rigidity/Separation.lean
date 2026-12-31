module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology Set
namespace Rigidity

private theorem compareOrder {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hn : f 0 ≠ 0)
    (eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ a * f t = t ^ b * g t) : b ≤ a := by
  by_contra! h
  have hba : 0 < b - a := sub_pos.mpr h
  have lim := (Real.continuousAt_rpow_const 0 (b-a) (.inr hba.le)).mul hg
  have eq' : f =ᶠ[𝓝[>] (0 : ℝ)] (fun t => t ^ (b-a) * g t) := by
    filter_upwards [eq, self_mem_nhdsWithin] with t ht hp
    change 0 < t at hp
    apply mul_left_cancel₀ (Real.rpow_pos_of_pos hp a).ne'
    rw [ht, ← mul_assoc, ← Real.rpow_add hp, add_sub_cancel]
  have hz := tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (lim.tendsto.mono_left nhdsWithin_le_nhds) eq'
  apply hn
  simpa [Real.zero_rpow hba.ne'] using hz

/-- A nonintegral power cannot relate two nonzero real-analytic germs. -/
theorem fractional_split {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ))
    {A B : ℝ → ℝ} (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0)
    (eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), A t = t ^ s * B t) :
    (∀ᶠ t in 𝓝 (0 : ℝ), A t = 0) ∧ (∀ᶠ t in 𝓝 (0 : ℝ), B t = 0) := by
  have az : ∀ᶠ t in 𝓝 (0 : ℝ), A t = 0 := by
    by_contra h
    have h' : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), B t = 0 := by
      intro hz
      apply h
      apply ha.frequently_zero_iff_eventually_zero.mp
      refine Filter.Frequently.filter_mono ?_ (nhdsGT_le_nhdsNE _)
      apply Filter.Eventually.frequently
      filter_upwards [eq, hz.filter_mono nhdsWithin_le_nhds] with t et zt
      rw [et, zt, mul_zero]
    obtain ⟨m,u,hu,hun,eu⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
    obtain ⟨n,v,hv,hvn,ev⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h'
    have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (m : ℝ) * u t = t ^ (s + (n : ℝ)) * v t := by
      filter_upwards [eq, eu.filter_mono nhdsWithin_le_nhds,
        ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t et tu tv ht
      change 0 < t at ht
      simp only [sub_zero, smul_eq_mul] at tu tv
      rw [Real.rpow_add ht, Real.rpow_natCast, Real.rpow_natCast,
          mul_assoc, ← tu, ← tv, et]
    have h1 := compareOrder hu.continuousAt hv.continuousAt hun e
    have h2 := compareOrder hv.continuousAt hu.continuousAt hvn (e.mono fun _ he => he.symm)
    apply hs ((m : ℤ) - (n : ℤ))
    push_cast
    linarith
  refine ⟨az, hb.frequently_zero_iff_eventually_zero.mp ?_⟩
  refine Filter.Frequently.filter_mono ?_ (nhdsGT_le_nhdsNE _)
  apply Filter.Eventually.frequently
  filter_upwards [eq, az.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t et zt ht
  exact (mul_eq_zero.mp (et.symm.trans zt)).resolve_left (Real.rpow_pos_of_pos ht s).ne'

theorem analytic_shift_pow {a t : ℝ} (h : a < t) (s : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => (u-a)^s) t := by
  have hlog : AnalyticAt ℝ (fun u : ℝ => Real.log (u-a)) t :=
    (analyticAt_id.sub analyticAt_const).log (sub_pos.mpr h)
  have he : AnalyticAt ℝ (fun u : ℝ => Real.exp (Real.log (u-a) * s)) t :=
    (hlog.mul analyticAt_const).rexp
  apply he.congr
  filter_upwards [lt_mem_nhds h] with u hu
  exact (Real.rpow_def_of_pos (sub_pos.mpr hu) s).symm

end Rigidity
