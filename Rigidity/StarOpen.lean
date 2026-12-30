import Rigidity.StarReduction
open Matrix Filter Topology
noncomputable section
namespace Rigidity.Star

lemma dense_det {I : Type} [Fintype I] [DecidableEq I] (A : Point 3 → Matrix I I ℝ)
    (ha : ∀ y i j, AnalyticAt ℝ (fun z => A z i j) y)
    (hn : ∃ y, (A y).det ≠ 0) : IsOpen {y | (A y).det ≠ 0} ∧
    Dense {y | (A y).det ≠ 0} := by
  obtain ⟨w,hw⟩ := hn
  have h : AnalyticOnNhd ℝ (fun z => (A z).det) Set.univ := by
    intro y _
    simp only [Matrix.det_apply']
    apply Finset.analyticAt_sum
    intro π _
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_prod
    intro i _
    exact ha y _ _
  refine ⟨isOpen_ne_fun (continuous_iff_continuousAt.mpr fun y =>
    (h y (Set.mem_univ _)).continuousAt) continuous_const,?_⟩
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  by_contra bad
  have ev : (fun z => (A z).det) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact Classical.byContradiction fun h' => bad ⟨y,hy,h'⟩
  exact hw (congrFun (h.eq_of_eventuallyEq (fun _ _ => analyticAt_const) ev) w)

lemma analytic_power (m : ℕ) (s : Pattern) (x : Config 5 3) (y : Point 3) (i k) :
    AnalyticAt ℝ (fun z => power m s x z i k) y := by
  have hp := (ContinuousLinearMap.proj k : Point 3 →L[ℝ] ℝ).analyticAt y
  exact analyticAt_const.mul ((hp.sub analyticAt_const).pow m)

set_option maxRecDepth 5000 in
lemma dense_full (m : ℕ) (s : Pattern) (x a b : Direction ℝ)
    (h : ∃ y, full (power m s x y) a b ≠ 0) :
    IsOpen {y | full (power m s x y) a b ≠ 0} ∧
    Dense {y | full (power m s x y) a b ≠ 0} := by
  unfold full form at h ⊢
  let g := power m s x
  refine dense_det (fun y => mat (power m s x y) (dotRow (power m s x y) a) (dotRow (power m s x y) b)) ?_ h
  intro y i j
  have hd (v : Direction ℝ) : AnalyticAt ℝ (fun z => dotRow (g z) v j) y := by
    unfold dotRow
    apply Finset.analyticAt_sum
    intro k _
    exact analyticAt_const.mul (analytic_power m s x y j k)
  induction i using Fin.cases with
  | zero => exact hd a
  | succ i =>
    induction i using Fin.cases with
    | zero => exact hd b
    | succ k =>
      simp only [mat_tail]
      exact analytic_power m s x y j k

lemma dense_four (m : ℕ) (s : Pattern) (x : Direction ℝ) (a : Fin 3 → Fin 3 → ℝ)
    (h : ∃ y, (fourMat (firstFour (power m s x y)) a).det ≠ 0) :
    IsOpen {y | (fourMat (firstFour (power m s x y)) a).det ≠ 0} ∧
    Dense {y | (fourMat (firstFour (power m s x y)) a).det ≠ 0} := by
  apply dense_det (fun y => fourMat (firstFour (power m s x y)) a) _ h
  intro y i j
  fin_cases i
  · induction j using Fin.cases with
    | zero => exact analyticAt_const
    | succ l =>
      change AnalyticAt ℝ (fun z => ∑ k, a l k * power m s x z l.succ.castSucc k) y
      apply Finset.analyticAt_sum
      intro k _
      exact analyticAt_const.mul (analytic_power m s x y _ _)
  · exact analytic_power m s x y j.castSucc 0
  · exact analytic_power m s x y j.castSucc 1
  · exact analytic_power m s x y j.castSucc 2
end Rigidity.Star
