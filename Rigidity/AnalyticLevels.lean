import Rigidity.Hypersurface
open Function Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f : E → ℝ}

def jet (v : E) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | n+1 => fun y => fderiv ℝ (jet v f n) y v

lemma jet_an (v : E) (h : AnalyticAt ℝ f x) (n : ℕ) : AnalyticAt ℝ (jet v f n) x := by
  induction n with
  | zero => exact h
  | succ n ih => exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ih.fderiv

lemma jet_lead (v : E) (h : AnalyticAt ℝ f x) (n m : ℕ) {u : ℝ → ℝ}
    (hu : AnalyticAt ℝ u 0) (hn : u 0 ≠ 0)
    (eq : ∀ᶠ t in 𝓝 (0:ℝ), jet v f n (x + t • v) = t^m * u t) :
    jet v f (n+m) x ≠ 0 := by
  induction m generalizing n u with
  | zero =>
    have z := eq.self_of_nhds
    simp only [zero_smul,add_zero,pow_zero,one_mul] at z
    rwa [Nat.add_zero,z]
  | succ m ih =>
    let w := fun t : ℝ => ((m:ℝ)+1) * u t + t * deriv u t
    have aw : AnalyticAt ℝ w 0 :=
      (analyticAt_const.mul hu).add (analyticAt_id.mul hu.deriv)
    have nw : w 0 ≠ 0 := by
      simp only [w,zero_mul,add_zero]
      exact mul_ne_zero (by positivity) hn
    rw [show n + (m+1) = n+1+m by omega]
    apply ih (n+1) aw nw
    have ct : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).continuousAt
        (x := 0) |>.tendsto
    filter_upwards [eventually_eventually_nhds.mpr eq,hu.eventually_analyticAt,
      ct.eventually (jet_an v h n).eventually_analyticAt] with t et ut ft
    have d : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have a := ft.differentiableAt.hasFDerivAt.comp_hasDerivAt t d
    have b := ((hasDerivAt_id' t).pow (m+1)).mul ut.differentiableAt.hasDerivAt
    have z := a.unique (b.congr_of_eventuallyEq et)
    change fderiv ℝ (jet v f n) (x + t • v) v = _
    rw [z]
    simp only [w,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    ring

theorem regular_jet (v : E) (h : AnalyticAt ℝ f x) (hx : f x = 0)
    (ne : ¬ ∀ᶠ t in 𝓝 (0:ℝ), f (x + t • v) = 0) :
    ∃ n, RegularZero (jet v f n) x := by
  have a : AnalyticAt ℝ (fun t : ℝ => f (x + t • v)) 0 := by
    have b : AnalyticAt ℝ (fun t : ℝ => x + t • v) 0 :=
      analyticAt_const.add (analyticAt_id.fun_smul analyticAt_const)
    exact (show AnalyticAt ℝ f (x + (0:ℝ) • v) by simpa).comp (f := fun t : ℝ => x + t • v) b
  obtain ⟨m,u,hu,nz,eq⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  have ex : ∃ n, jet v f n x ≠ 0 :=
    ⟨_,jet_lead v h 0 m hu nz (by simpa [jet,smul_eq_mul] using eq)⟩
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 from by
    intro q
    have z := Nat.find_spec ex
    rw [q] at z
    exact z hx)
  have d := Nat.find_spec ex
  rw [en] at d
  have z : jet v f n x = 0 := of_not_not (Nat.find_min ex (by omega))
  refine ⟨n,z,(jet_an v h n).contDiffAt,?_⟩
  intro r
  change fderiv ℝ (jet v f n) x v ≠ 0 at d
  exact ⟨(r / fderiv ℝ (jet v f n) x v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ d]⟩

open TopologicalSpace
theorem analytic_level_cover [SeparableSpace E] (h : AnalyticAt ℝ f x) (hx : f x = 0)
    (dense : Dense {y | f y ≠ 0}) :
    ∃ i : ℕ × ℕ, RegularZero (jet (denseSeq E i.1) f i.2) x := by
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  obtain ⟨y,hy,ny⟩ := dense.inter_open_nonempty _ Metric.isOpen_ball
    ⟨x,Metric.mem_ball_self hr⟩
  let U := {z | x + z ∈ Metric.ball x r ∧ f (x + z) ≠ 0}
  have mem : y - x ∈ interior U := by
    apply mem_interior_iff_mem_nhds.mpr
    have t : Tendsto (fun z => x + z) (𝓝 (y-x)) (𝓝 y) := by
      simpa using (continuous_const.add continuous_id : Continuous (fun z : E => x + z)).continuousAt
        (x := y-x) |>.tendsto
    exact t.eventually ((Metric.isOpen_ball.eventually_mem hy).and
      ((ball hy : AnalyticAt ℝ f y).continuousAt.eventually_ne ny))
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_mem_open isOpen_interior ⟨_,mem⟩
  let v := denseSeq E i
  have hv : x + v ∈ Metric.ball x r ∧ f (x + v) ≠ 0 := (show denseSeq E i ∈ U from interior_subset hi)
  have a : AnalyticOnNhd ℝ (fun t : ℝ => f (x + t • v)) (Icc (0:ℝ) 1) := by
    intro t ht
    have m : x + t • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left] at hv
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hv.1
    exact (ball m : AnalyticAt ℝ f _).comp (f := fun t : ℝ => x + t • v)
      (analyticAt_const.add (analyticAt_id.fun_smul analyticAt_const))
  have ne : ¬ ∀ᶠ t in 𝓝 (0:ℝ), f (x + t • v) = 0 := by
    intro z
    have q := a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
      (left_mem_Icc.mpr zero_le_one) z (right_mem_Icc.mpr zero_le_one)
    exact hv.2 (by simpa using q)
  obtain ⟨j,hj⟩ := regular_jet v h hx ne
  exact ⟨(i,j),hj⟩
end Rigidity
