module

public import Rigidity.Tight
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open MeasureTheory Filter Topology Set Function
open scoped Classical
noncomputable section
namespace Rigidity

lemma ae_line_ne {U : Set ℝ} {f : ℝ → ℝ} (hu : IsPreconnected U)
    (ha : AnalyticOnNhd ℝ f U) (h0 : 0 ∈ U) (hn : f 0 ≠ 0) :
    ∀ᵐ t : ℝ, t ∈ U → f t ≠ 0 := by
  let S := {t ∈ U | f t = 0}
  haveI : DiscreteTopology S := by
    apply discreteTopology_subtype_iff.mpr
    intro t ht
    rw [inf_principal_eq_bot]
    by_contra hf
    have fr : ∃ᶠ z in 𝓝[≠] t, f z = 0 := by
      intro he
      exact hf (he.mono fun z hz hz' => hz hz'.2)
    exact hn (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hu ht.1 fr h0)
  have cnt : S.Countable := countable_coe_iff.mp
    (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  apply ae_iff.mpr
  exact measure_mono_null (fun t h => by simp only [Set.mem_setOf_eq,not_forall,not_not] at h; exact ⟨h.choose,h.choose_spec⟩)
    (cnt.measure_zero _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma ae_on_convex (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E}
    (ho : IsOpen U) (hc : Convex ℝ U) {a : E} (ha : a ∈ U)
    {f : E → ℝ} (cf : Continuous f) (hn : f a ≠ 0)
    (an : ∀ v : E, ∀ t : ℝ, a + t • v ∈ U → AnalyticAt ℝ (fun s : ℝ => f (a + s • v)) t) :
    ∀ᵐ x ∂μ, x ∈ U → f x ≠ 0 := by
  let P := fun (v : E) (t : ℝ) => a + t • v ∈ U → f (a + t • v) ≠ 0
  have h (v : E) : ∀ᵐ t : ℝ, P v t := by
    let V := {t : ℝ | a + t • v ∈ U}
    have cv : Convex ℝ V := by
      intro r hr s hs b c hb hc' sum
      change a + (b • r + c • s) • v ∈ U
      have he : a + (b • r + c • s) • v = b • (a + r • v) + c • (a + s • v) := by
        rw [add_smul,smul_add,smul_add,smul_assoc,smul_assoc]
        have e : b • a + c • a = a := by rw [← add_smul,sum,one_smul]
        abel_nf
        linear_combination (norm := module) -e
      rw [he]
      exact hc hr hs hb hc' sum
    apply ae_line_ne (U := V) (f := fun t => f (a + t • v)) cv.isPreconnected (an v)
    · change a + (0:ℝ) • v ∈ U
      simpa using ha
    · simpa using hn
  have meas : MeasurableSet {z : E × ℝ | P z.1 z.2} := by
    have c : Continuous (fun z : E × ℝ => a + z.2 • z.1) := by fun_prop
    simp only [P,imp_iff_not_or]
    exact (ho.preimage c).measurableSet.compl.union
      (isOpen_ne_fun (cf.comp c) continuous_const).measurableSet
  have rev := (Measure.ae_ae_comm (μ := μ) (ν := volume) (p := P) meas).mp (ae_of_all _ h)
  have nz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  obtain ⟨t,ht,ne⟩ := (rev.and nz).exists
  have q := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ne)).comp
    (quasiMeasurePreserving_add_left μ (-a))
  filter_upwards [q.ae ht] with x hx
  simpa [P,smul_inv_smul₀ ne] using hx

variable {n d : ℕ} {p : ℝ} {G : Graph n}
lemma analytic_diff (i : Slot G d) (a v : Config n d) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => diff (a + s • v) i) t := by
  have eq : (fun s : ℝ => diff (a + s • v) i) = fun s => diff a i + s * diff v i := by
    funext s
    simp only [diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  rw [eq]
  exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)

lemma ae_strict (G : Graph n) (d : ℕ) :
    ∀ᵐ x : Config n d, ∀ i : Slot G d, diff x i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  obtain ⟨a,h⟩ := (strict_dense G d).nonempty
  have q := ae_on_convex volume isOpen_univ convex_univ (mem_univ a)
    (diff_cont i) (h i) (fun v t _ => analytic_diff i a v t)
  simpa using q

def region (s : Slot G d → Bool) : Set (Config n d) :=
  {x | ∀ i, 0 < (if s i then (-1:ℝ) else 1) * diff x i}

lemma region_open (s : Slot G d → Bool) : IsOpen (region s) := by
  unfold region
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.mul (diff_cont i))

lemma region_convex (s : Slot G d → Bool) : Convex ℝ (region s) := by
  intro a ha b hb r t hr ht h i
  let c : ℝ := if s i then -1 else 1
  have eq : c * diff (r • a + t • b) i = r * (c * diff a i) + t * (c * diff b i) := by
    simp only [diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  change 0 < c * diff (r • a + t • b) i
  rw [eq]
  rcases hr.eq_or_lt with e|e
  · subst r; simp at h; subst t; simpa [c] using hb i
  · exact add_pos_of_pos_of_nonneg (mul_pos e (ha i)) (mul_nonneg ht (hb i).le)

lemma analytic_weight (i : Slot G d) (a v : Config n d) (t : ℝ)
    (h : diff (a + t • v) i ≠ 0) :
    AnalyticAt ℝ (fun s : ℝ => weights G p (a + s • v) i) t := by
  let f := fun s : ℝ => diff (a + s • v) i
  have an : AnalyticAt ℝ f t := analytic_diff i a v t
  rcases lt_or_gt_of_ne h with neg|pos
  · have ht : 0 < -f t := neg_pos.mpr neg
    have aa : AnalyticAt ℝ (fun s => (-1:ℝ) * Real.exp (Real.log (-f s) * (p-1))) t :=
      analyticAt_const.mul ((an.neg.log ht).mul analyticAt_const).rexp
    apply aa.congr
    filter_upwards [an.continuousAt.eventually (gt_mem_nhds (show f t < 0 from neg))] with s hs
    have hn : f s < 0 := hs
    change _ = (if f s < 0 then (-1:ℝ) else 1) * |f s|^(p-1)
    rw [if_pos hn,abs_of_neg hn,Real.rpow_def_of_pos (neg_pos.mpr hn)]
  · have ht : 0 < f t := pos
    have aa : AnalyticAt ℝ (fun s => Real.exp (Real.log (f s) * (p-1))) t :=
      ((an.log ht).mul analyticAt_const).rexp
    apply aa.congr
    filter_upwards [an.continuousAt.eventually (lt_mem_nhds ht)] with s hs
    have hn : 0 < f s := hs
    change _ = (if f s < 0 then (-1:ℝ) else 1) * |f s|^(p-1)
    rw [if_neg (not_lt.mpr hn.le),one_mul,abs_of_pos hn,Real.rpow_def_of_pos hn]

lemma ae_independent (hp : 1 < p) (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hf : Forests G d) :
    ∀ᵐ x : Config n d, IndependentAt G p x := by
  have good (s : Slot G d → Bool) : ∀ᵐ x : Config n d, x ∈ region s → IndependentAt G p x := by
    by_cases h : (region s).Nonempty
    · obtain ⟨a,ha,W,hw⟩ := dense_iff_inter_open.mp (dense_independent hs hf) (region s)
        (region_open s) h
      let f := fun y : Config n d => (test W (weights G p y)).det
      have cf : Continuous f := by
        apply Continuous.matrix_det
        apply continuous_matrix
        intro e j
        simp only [test,Matrix.of_apply,rate]
        apply continuous_finsetSum
        intro k _
        exact ((continuous_slopeP hp).comp (diff_cont (e,k))).mul continuous_const
      have an (v : Config n d) (t : ℝ) (ht : a + t • v ∈ region s) :
          AnalyticAt ℝ (fun r : ℝ => f (a + r • v)) t := by
        apply (test_multi W).analytic_curve Finset.univ (fun r => weights G p (a + r • v)) t
        · intro i _
          apply analytic_weight
          exact (mul_ne_zero_iff.mp (ht i).ne').2
        · simp
      filter_upwards [ae_on_convex volume (region_open s) (region_convex s) ha cf hw an]
        with y hy hm
      exact ⟨W,hy hm⟩
    · exact ae_of_all _ fun y hy => (h ⟨y,hy⟩).elim
  filter_upwards [ae_all_iff.mpr good,ae_strict G d] with x hx hn
  apply hx (fun i => decide (diff x i < 0))
  intro i
  rcases lt_or_gt_of_ne (hn i) with h|h
  · simp [h]
  · simp [not_lt.mpr h.le,h]

theorem noninteger_full_measure (n d : ℕ) {p : ℝ} (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) :
    ∃ U : Set (Config n d), IsOpen U ∧ Dense U ∧ volume Uᶜ = 0 ∧
      ∀ x ∈ U, ∀ G : Graph n, MaxRank G p x ∧
        (IndependentAt G p x ↔ Forests G d) ∧ (Forests G d ↔ Sparse G d) ∧
        IsLeast {r : ℕ | ∃ T : Graph n, T ≤ G ∧ r = ec G - ec T + (n - cc T) * d}
          (rowRank G p x) := by
  let U := {x : Config n d | Universal p x}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ∀ᶠ y in 𝓝 x, ∀ G : Graph n, Forests G d → IndependentAt G p y
    apply eventually_all.mpr
    intro G
    by_cases h : Forests G d
    · exact (independent_open hp (hx G h)).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ he => (h he).elim
  obtain ⟨V,_,hd,hv⟩ := simultaneous_noninteger n d hp hs
  refine ⟨U,ho,hd.mono (fun x hx G => (hv x hx G).2.1.mpr),?_,?_⟩
  · change volume {x : Config n d | ¬ (∀ G : Graph n, Forests G d → IndependentAt G p x)} = 0
    apply ae_iff.mp
    apply ae_all_iff.mpr
    intro G
    by_cases h : Forests G d
    · exact (ae_independent hp hs h).mono fun _ hi _ => hi
    · exact ae_of_all _ fun _ he => (h he).elim
  · intro x hx G
    exact ⟨fun _ => rank_le_of_transfer fun H _ hi => hx H (necessary_forests hi),
      ⟨necessary_forests,hx G⟩,sparse_iff_forests.symm,rank_minimum hx G⟩
end Rigidity
