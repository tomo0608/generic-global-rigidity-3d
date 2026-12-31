module

public import Rigidity.Curve
public import Rigidity.Results

@[expose] public section

open Function Set Filter Topology
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G H : Graph n} {p : ℝ} {x : Config n d}

lemma chamber (hn : ∀ i : Slot G d, diff x i ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ i : Slot G d, diff y i ≠ 0 ∧ (diff y i < 0 ↔ diff x i < 0) := by
  apply eventually_all.mpr
  intro i
  rcases lt_or_gt_of_ne (hn i) with h|h
  · filter_upwards [(diff_cont i).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ⟨ne_of_lt hy,iff_of_true hy h⟩
  · filter_upwards [(diff_cont i).continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact ⟨ne_of_gt hy,iff_of_false (not_lt_of_ge (le_of_lt hy)) (not_lt_of_ge h.le)⟩

lemma independent_near (hp : 1 < p) (hn : ∀ i : Slot G d, diff x i ≠ 0)
    (h : IndependentAt G p x) : ∀ᶠ y in 𝓝 x, IndependentAt G p y := by
  obtain ⟨W,hw⟩ := h
  let w := fun y : Config n d => fun i : Slot G d =>
    (if diff x i < 0 then (-1:ℝ) else 1) * |diff y i| ^ (p-1)
  have ct : Continuous (fun y => (test W (w y)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro e f
    simp only [test,Matrix.of_apply,rate]
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.mul ((diff_cont _).abs.rpow_const (fun _ => .inr (by linarith)))).mul
      continuous_const
  filter_upwards [chamber hn,ct.continuousAt.eventually_ne (x := x) (y := 0) hw] with y hy he
  have e : weights G p y = w y := by
    funext i
    simp only [weights,w,(hy i).2]
  exact ⟨W,by rw [e]; exact he⟩

lemma spans_of_rank (le : H ≤ G) (hr : rowRank G p x ≤ rowRank H p x) :
    Spans H G p x := by
  have sub : LinearMap.ker (rowMap G p x) ≤ LinearMap.ker (rowMap H p x) := by
    intro u hu
    exact LinearMap.mem_ker.mpr (funext fun f =>
      congrFun (LinearMap.mem_ker.mp hu) ⟨f.val,f.property.1,le f.property.2⟩)
  have eq := le_antisymm hr (rank_mono le)
  unfold rowRank at eq
  have a := (rowMap G p x).finrank_range_add_finrank_ker
  have b := (rowMap H p x).finrank_range_add_finrank_ker
  have e := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  intro u hu
  have mem : u ∈ LinearMap.ker (rowMap H p x) := LinearMap.mem_ker.mpr (funext hu)
  rw [← e] at mem
  exact congrFun (LinearMap.mem_ker.mp mem)

lemma smooth_measure (hn : ∀ i : Slot G d, diff x i ≠ 0) :
    ContDiffAt ℝ 1 (measurements G p) x := by
  apply contDiffAt_pi.mpr
  intro e
  apply ContDiffAt.sum (s := Finset.univ) (f := fun k y => |diff y (e,k)|^p)
  intro k _
  have hc : ContDiffAt ℝ (↑(1 : ℕ∞)) (fun y => diff y (e,k)) x :=
    (edgeCLM (e,k)).contDiff.contDiffAt
  exact (hc.abs (hn _)).rpow_const_of_ne (abs_ne_zero.mpr (hn _))

lemma regular_curve (hp : 1 < p) (hn : ∀ i : Slot G d, diff x i ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, rowRank G p y ≤ rowRank G p x)
    {u : Config n d} (hu : ∀ e, rate (weights G p x) u e = 0) :
    ∃ c : ℝ → Config n d, c 0 = x ∧ HasDerivAt c u 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), measurements G p (c t) = measurements G p x := by
  obtain ⟨H,le,hs,hi⟩ := basis_rows G p x
  have sub (y : Config n d) (hy : ∀ i : Slot G d, diff y i ≠ 0) :
      ∀ i : Slot H d, diff y i ≠ 0 := fun i =>
    hy (⟨i.1.val,i.1.property.1,le i.1.property.2⟩,i.2)
  have hz : p ≠ 0 := by linarith
  apply fiber_curve (smooth_measure (sub x hn)) (strictMeasurements hp (sub x hn)).hasFDerivAt
  · intro v
    obtain ⟨w,hw⟩ := fullRows_iff_surjective.mp hi (fun e => v e / p)
    refine ⟨w,?_⟩
    funext e
    rw [deriv_apply,hw]
    exact mul_div_cancel₀ _ hz
  · ext e
    rw [deriv_apply,show rate (weights H p x) u e = 0 from
      hu ⟨e.val,e.property.1,le e.property.2⟩,mul_zero]; rfl
  · filter_upwards [chamber hn,hr,independent_near hp (sub x hn) hi] with y hy r ind
    have ny := fun i => (hy i).1
    have sp : Spans H G p y := spans_of_rank le (r.trans ((rank_mono_spans hs).trans
      (by rw [rank_independent hi,rank_independent ind])))
    refine ⟨_,_,(strictMeasurements hp (sub y ny)).hasFDerivAt,
      (strictMeasurements hp ny).hasFDerivAt,?_⟩
    intro v hv
    have z : ∀ e, rate (weights H p y) v e = 0 := by
      intro e
      have eq : derivAll H p y v e = 0 := congrFun hv e
      rw [deriv_apply] at eq
      exact (mul_eq_zero.mp eq).resolve_left hz
    ext e
    rw [deriv_apply,sp v z e,mul_zero]; rfl
end Rigidity
