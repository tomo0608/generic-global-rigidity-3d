module

public import Rigidity.Separation

@[expose] public section

open Filter Topology Set Function
namespace Rigidity
noncomputable section

variable {ι : Type} [DecidableEq ι] {P : (ι → ℝ) → ℝ}

/-- Affine dependence on every individual input. -/
def MultiAffine (P : (ι → ℝ) → ℝ) : Prop :=
  ∀ (u : ι → ℝ) i, P u = P (update u i 0) +
    u i * (P (update u i 1) - P (update u i 0))

theorem MultiAffine.analytic_curve (h : MultiAffine P) (S : Finset ι)
    (f : ℝ → ι → ℝ) (b : ℝ) (ha : ∀ i ∈ S, AnalyticAt ℝ (fun t => f t i) b)
    (hc : ∀ i ∉ S, ∀ t, f t i = f b i) : AnalyticAt ℝ (fun t => P (f t)) b := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he : (fun t => P (f t)) = fun _ => P (f b) := by
      funext t
      exact congrArg P (funext fun i => hc i (by simp) t)
    rw [he]
    exact analyticAt_const
  | @insert i S hi ih =>
    have h' (v : ℝ) : AnalyticAt ℝ (fun t => P (update (f t) i v)) b := by
      apply ih (fun t => update (f t) i v)
      · intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simpa only [update_of_ne ne] using ha j (Finset.mem_insert_of_mem hj)
      · intro j hj t
        by_cases hji : j = i
        · subst j; simp only [Function.update_self]
        · simp only [update_of_ne hji, hc j (by simp [hji,hj]) t]
    have ht := (h' 0).add ((ha i (by simp)).mul ((h' 1).sub (h' 0)))
    exact ht.congr (Eventually.of_forall fun t => (h (f t) i).symm)

/-- Peeling the largest shift leaves one fewer moving input. -/
theorem MultiAffine.unique_shifts (h : MultiAffine P) {s : ℝ}
    (hs : ∀ z : ℤ, s ≠ (z : ℝ)) (r : ι → ℝ) (hr : Injective r)
    (a : ι → ℝ) (S : Finset ι) (b : ℝ) (hb : ∀ i ∈ S, r i < b)
    (zero : ∀ᶠ t in 𝓝 b, P (fun i => if i ∈ S then (t-r i)^s else a i) = 0) :
    P a = 0 := by
  revert b
  refine Finset.strongInductionOn S ?_
  intro S ih b hb zero
  ·
    by_cases empty : S = ∅
    · simpa [empty] using zero.self_of_nhds
    obtain ⟨i, hi, hm⟩ := S.exists_max_image r (Finset.nonempty_iff_ne_empty.mpr empty)
    let c := r i
    let f := fun (t : ℝ) (j : ι) => if j ∈ S then (t-r j)^s else a j
    have an : AnalyticOnNhd ℝ (fun t => P (f t)) (Ioi c) := by
      intro u hu
      apply h.analytic_curve S f u
      · intro j hj
        simpa only [f, if_pos hj] using analytic_shift_pow ((hm j hj).trans_lt hu) s
      · intro j hj t
        simp [f,hj]
    have ident := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
      (show b ∈ Ioi c from hb i hi) zero
    have lower : ∀ j ∈ S.erase i, r j < c := by
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      exact lt_of_le_of_ne (hm j hj) (hr.ne hne)
    let F := fun (v t : ℝ) => P (update (f (t+c)) i v)
    have af (v : ℝ) : AnalyticAt ℝ (F v) 0 := by
      apply h.analytic_curve (S.erase i) (fun t => update (f (t+c)) i v) 0
      · intro j hj
        obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
        have aa : AnalyticAt ℝ (fun t : ℝ => t+c) 0 := analyticAt_id.add analyticAt_const
        have bb := (analytic_shift_pow (a := r j) (t := (0:ℝ)+c)
          (by simpa using lower j hj) s).comp (f := fun t : ℝ => t + c) aa
        simpa only [update_of_ne hne, f, if_pos hjs, comp_def] using bb
      · intro j hj t
        by_cases eq : j = i
        · subst j; simp
        · have no : j ∉ S := fun m => hj (Finset.mem_erase.mpr ⟨eq,m⟩)
          simp [eq, f, no]
    have rel : ∀ᶠ t in 𝓝[>] (0 : ℝ), F 0 t = t^s * (F 0 t - F 1 t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have he : P (f (t+c)) = 0 := ident (show t+c ∈ Ioi c from lt_add_of_pos_left c (show 0 < t from ht))
      rw [h (f (t+c)) i] at he
      have ev : f (t+c) i = t^s := by simp [f, hi, c]
      rw [ev] at he
      change F 0 t + t^s * (F 1 t - F 0 t) = 0 at he
      linarith
    obtain ⟨hz, hd⟩ := fractional_split hs (af 0) ((af 0).sub (af 1)) rel
    apply ih (S.erase i) (Finset.erase_ssubset hi) c lower
    have lim : Tendsto (fun t : ℝ => t - c) (𝓝 c) (𝓝 0) := by
      simpa [Pi.sub_def, id] using (continuousAt_id (x := c)).sub (continuousAt_const (y := c)) |>.tendsto
    filter_upwards [lim.eventually hz, lim.eventually hd] with t z d
    let u := fun j => if j ∈ S.erase i then (t - r j)^s else a j
    have up (v : ℝ) : P (update u i v) = F v (t-c) := by
      unfold F
      rw [sub_add_cancel]
      apply congrArg P
      funext j
      by_cases eq : j = i
      · subst j; simp
      · simp [eq,u,f]
    change P u = 0
    change F 0 (t-c) = 0 at z
    change F 0 (t-c) - F 1 (t-c) = 0 at d
    rw [h u i, up, up, z, ← sub_eq_zero.mp d, z]
    ring

theorem MultiAffine.line_nonvanishing [Fintype ι] (h : MultiAffine P)
    {s : ℝ} (hs : ∀ z : ℤ, s ≠ (z : ℝ)) (r : ι → ℝ) (hr : Injective r)
    {a : ι → ℝ} (ha : P a ≠ 0) (b : ℝ) (hb : ∀ i, r i < b) :
    ∃ᶠ t in 𝓝 b, P (fun i => (t-r i)^s) ≠ 0 := by
  by_contra h0
  apply ha
  apply h.unique_shifts hs r hr a Finset.univ b (fun i _ => hb i)
  rw [not_frequently] at h0
  filter_upwards [h0] with t ht
  simpa only [Finset.mem_univ, if_true] using not_not.mp ht

end
end Rigidity
