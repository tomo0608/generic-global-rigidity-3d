import Mathlib.Data.Real.Irrational
import Rigidity.Separation
open Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity

/-- Distinct exponents modulo integers separate analytic coefficients at a branch point. -/
theorem separate_powers {ι : Type} (S : Finset ι) (q : ι → ℝ) (A : ι → ℝ → ℝ)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ z : ℤ, q i - q j ≠ z)
    (an : ∀ i ∈ S, AnalyticAt ℝ (A i) 0)
    (zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ i ∈ S, t ^ q i * A i t = 0) :
    ∀ i ∈ S, ∀ᶠ t in 𝓝 (0 : ℝ), A i t = 0 := by
  let T := S.filter fun i => ¬ ∀ᶠ t in 𝓝 (0 : ℝ), A i t = 0
  intro j hj
  by_contra bad
  have sub : T ⊆ S := Finset.filter_subset _ _
  have fact (i) (hi : i ∈ T) : ∃ m : ℕ, ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), A i t = t ^ m * u t := by
    obtain ⟨m,u,hu,hn,h⟩ := (an i (sub hi)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
      (Finset.mem_filter.mp hi).2
    exact ⟨m,u,hu,hn,by simpa [EventuallyEq,smul_eq_mul] using h⟩
  choose! m u hu hn he using fact
  let r := fun i => q i + m i
  obtain ⟨k,hk,lo⟩ := T.exists_min_image r ⟨j,Finset.mem_filter.mpr ⟨hj,bad⟩⟩
  have strict (i) (hi : i ∈ T) (ne : i ≠ k) : r k < r i := by
    apply lt_of_le_of_ne (lo i hi)
    intro h
    apply sep i (sub hi) k (sub hk) ne ((m k : ℤ) - (m i : ℤ))
    unfold r at h
    push_cast
    linarith
  let F := fun i (t : ℝ) => t ^ (r i - r k) * u i t
  have lim : Tendsto (fun t => ∑ i ∈ T, F i t) (𝓝[>] (0:ℝ)) (𝓝 (∑ i ∈ T, F i 0)) := by
    apply tendsto_finset_sum
    intro i hi
    exact ((Real.continuousAt_rpow_const 0 _ (.inr (sub_nonneg.mpr (lo i hi)))).mul
      (hu i hi).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have omitZero : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ S, i ∉ T → A i t = 0 := by
    apply S.eventually_all.mpr
    intro i hi
    by_cases h : i ∈ T
    · exact Eventually.of_forall fun _ no => (no h).elim
    have z : ∀ᶠ t in 𝓝 (0 : ℝ), A i t = 0 :=
      of_not_not fun nh => h (Finset.mem_filter.mpr ⟨hi,nh⟩)
    exact z.mono fun _ h _ => h
  have eq : (fun t => ∑ i ∈ T, F i t) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
    filter_upwards [zero,self_mem_nhdsWithin,omitZero.filter_mono nhdsWithin_le_nhds,
      (T.eventually_all.mpr he).filter_mono nhdsWithin_le_nhds] with t hz ht ho hf
    change 0 < t at ht
    apply mul_left_cancel₀ (Real.rpow_pos_of_pos ht (r k)).ne'
    rw [mul_zero,← hz,Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_subset sub (fun i hi no => by rw [ho i hi no,mul_zero]))
    apply Finset.sum_congr rfl
    intro i hi
    unfold F
    rw [← mul_assoc,← Real.rpow_add ht,add_sub_cancel,hf i hi]
    unfold r
    rw [Real.rpow_add ht,Real.rpow_natCast,mul_assoc]
  have z := tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds eq
  rw [Finset.sum_eq_single k] at z
  · exact hn k hk (by simpa [F] using z)
  · intro i hi ne
    simp [F,Real.zero_rpow (sub_pos.mpr (strict i hi ne)).ne']
  · exact fun no => (no hk).elim

theorem irrational_substitution {s : ℝ} (hs : Irrational s) (S : Finset ℕ)
    (A : ℕ → ℝ → ℝ) (an : ∀ i ∈ S, AnalyticAt ℝ (A i) 0)
    (zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ i ∈ S, (t ^ s) ^ i * A i t = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v : ℝ, ∑ i ∈ S, v ^ i * A i t = 0 := by
  have sep (i : ℕ) (_ : i ∈ S) (j : ℕ) (_ : j ∈ S) (ne : i ≠ j) (z : ℤ) :
      s * (i : ℝ) - s * (j : ℝ) ≠ z := by
    have h : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    simpa [mul_sub] using (hs.mul_intCast h).ne_int z
  have eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ i ∈ S, t ^ (s * (i : ℝ)) * A i t = 0 := by
    filter_upwards [zero,self_mem_nhdsWithin] with t ht tp
    simpa only [Real.rpow_mul_natCast (show 0 ≤ t from le_of_lt tp)] using ht
  have h := separate_powers S (fun i => s * (i : ℝ)) A sep an eq
  filter_upwards [S.eventually_all.mpr h] with t ht v
  exact Finset.sum_eq_zero fun i hi => by rw [ht i hi,mul_zero]
end Rigidity
