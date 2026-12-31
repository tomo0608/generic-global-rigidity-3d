module

public import Rigidity.Synthesis

@[expose] public section

open Filter Topology Function
open scoped Classical
noncomputable section
namespace Rigidity
variable {p : ℝ} {n d : ℕ} {G : Graph n} {x : Config n d}

def slopeP (p a : ℝ) := (if a < 0 then (-1:ℝ) else 1) * |a|^(p-1)

lemma continuous_slopeP (hp : 1 < p) : Continuous (slopeP p) := by
  have c : Continuous (fun a : ℝ => |a|^(p-1)) :=
    continuous_id'.abs.rpow_const (fun _ => .inr (by linarith))
  have h := c.if_le c.neg (continuous_const (y := (0:ℝ))) continuous_id'
    (by intro a ha; subst a; simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')])
  convert h using 1
  funext a
  simp only [slopeP,← not_lt]
  split_ifs <;> simp_all

lemma deriv_abs_power (hp : 1 < p) (a : ℝ) :
    HasDerivAt (fun t : ℝ => |t|^p) (p * slopeP p a) a := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · have ha : HasDerivAt (fun t : ℝ => |t|) (-1) a := (hasDerivAt_id' a).neg.congr_of_eventuallyEq (by filter_upwards [gt_mem_nhds h] with t ht; exact abs_of_neg ht)
    convert ha.rpow_const (p := p) (.inr hp.le) using 1
    simp [slopeP,h]
  · have hz : p ≠ 0 := by linarith
    simp only [slopeP,abs_zero,Real.zero_rpow (sub_ne_zero.mpr hp.ne'),mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
    have c : Continuous (fun a : ℝ => |a|^(p-1)) :=
      continuous_id'.abs.rpow_const (fun _ => .inr (by linarith))
    have ht : Tendsto (fun a : ℝ => |a|^(p-1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        (c.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    simp [Real.norm_eq_abs,Real.zero_rpow hz,abs_mul,abs_of_nonneg
      (Real.rpow_nonneg (abs_nonneg t) p),Real.rpow_sub_one (abs_ne_zero.mpr ne),div_eq_mul_inv,mul_comm]
  · have ha : HasDerivAt (fun t : ℝ => |t|) 1 a := (hasDerivAt_id' a).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds h] with t ht; exact abs_of_pos ht)
    convert ha.rpow_const (p := p) (.inr hp.le) using 1
    simp [slopeP,not_lt.mpr h.le]

lemma smooth_abs_power (hp : 1 < p) : ContDiff ℝ 1 (fun t : ℝ => |t|^p) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (deriv_abs_power hp t).differentiableAt,?_⟩
  rw [show deriv (fun t : ℝ => |t|^p) = fun a => p * slopeP p a from funext fun a => (deriv_abs_power hp a).deriv]
  exact continuous_const.mul (continuous_slopeP hp)

lemma all_strict (hp : 1 < p) :
    HasStrictFDerivAt (measurements G p) (derivAll G p x) x := by
  apply hasStrictFDerivAt_pi.mpr
  intro e
  apply HasStrictFDerivAt.fun_sum (u := Finset.univ) (A := fun k y => |diff y (e,k)|^p)
  intro k _
  exact ((smooth_abs_power hp).contDiffAt.hasStrictDerivAt'
    (deriv_abs_power hp (diff x (e,k))) one_ne_zero).comp_hasStrictFDerivAt x
      (edgeCLM (e,k)).hasStrictFDerivAt

lemma independent_open (hp : 1 < p) (h : IndependentAt G p x) :
    ∀ᶠ y in 𝓝 x, IndependentAt G p y := by
  obtain ⟨W,hw⟩ := h
  have ct : Continuous (fun y => (test W (weights G p y)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro e f
    simp only [test,Matrix.of_apply,rate]
    apply continuous_finsetSum
    intro k _
    exact ((continuous_slopeP hp).comp (diff_cont (e,k))).mul continuous_const
  filter_upwards [ct.continuousAt.eventually_ne (x := x) (y := 0) hw] with y hy
  exact ⟨W,hy⟩

lemma all_smooth (hp : 1 < p) : ContDiffAt ℝ 1 (measurements G p) x := by
  apply contDiffAt_pi.mpr
  intro e
  apply ContDiffAt.sum (s := Finset.univ) (f := fun k y => |diff y (e,k)|^p)
  intro k _
  exact ((smooth_abs_power hp).comp (edgeCLM (e,k)).contDiff).contDiffAt

lemma regular_curve_all (hp : 1 < p)
    (hr : ∀ᶠ y in 𝓝 x, rowRank G p y ≤ rowRank G p x)
    {u : Config n d} (hu : ∀ e, rate (weights G p x) u e = 0) :
    ∃ c : ℝ → Config n d, c 0 = x ∧ HasDerivAt c u 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), measurements G p (c t) = measurements G p x := by
  obtain ⟨H,le,hs,hi⟩ := basis_rows G p x
  have hz : p ≠ 0 := by linarith
  apply fiber_curve (all_smooth (G := H) (x := x) hp) (all_strict hp).hasFDerivAt
  · intro v
    obtain ⟨w,hw⟩ := fullRows_iff_surjective.mp hi (fun e => v e / p)
    refine ⟨w,?_⟩
    funext e
    rw [deriv_apply,hw]
    exact mul_div_cancel₀ _ hz
  · ext e
    rw [deriv_apply,show rate (weights H p x) u e = 0 from
      hu ⟨e.val,e.property.1,le e.property.2⟩,mul_zero]; rfl
  · filter_upwards [hr,independent_open hp hi] with y r ind

    have sp : Spans H G p y := spans_of_rank le (r.trans ((rank_mono_spans hs).trans
      (by rw [rank_independent hi,rank_independent ind])))
    refine ⟨_,_,(all_strict hp).hasFDerivAt,
      (all_strict hp).hasFDerivAt,?_⟩
    intro v hv
    have z : ∀ e, rate (weights H p y) v e = 0 := by
      intro e
      have eq : derivAll H p y v e = 0 := congrFun hv e
      rw [deriv_apply] at eq
      exact (mul_eq_zero.mp eq).resolve_left hz
    ext e
    rw [deriv_apply,sp v z e,mul_zero]; rfl
theorem Local.infRigid_at_max (h : Local G p x) (hp : 1 < p) (hne : p ≠ 2)
    (hr : ∀ᶠ y in 𝓝 x, rowRank G p y ≤ rowRank G p x) : InfRigid G p x := by
  intro u hu a b
  obtain ⟨c,c0,dc,hc⟩ := regular_curve_all hp hr hu
  obtain ⟨U,ho,hx,hi⟩ := h.isolated hp hne b
  let z := fun t : ℝ => fun i => c t i + (x b - c t b)
  have z0 : z 0 = x := by funext i; simp [z,c0]
  have cz : ContinuousAt z 0 := by
    have cc := dc.continuousAt
    apply continuousAt_pi.mpr
    intro i
    exact ((continuous_apply i).continuousAt.comp cc).add
      (continuousAt_const.sub ((continuous_apply b).continuousAt.comp cc))
  have tz : Tendsto z (𝓝 0) (𝓝 x) := z0 ▸ cz.tendsto
  have eq : (fun t => c t a - c t b) =ᶠ[𝓝 0] fun _ => x a - x b := by
    filter_upwards [hc,tz.eventually (ho.mem_nhds hx)] with t ht hm
    have fix : z t = x := by
      apply hi _ hm _ (by simp [z])
      intro i j hij
      rw [equivalent_of_measurements ht i j hij]
      simp [measureP,z]
    have e : c t a + (x b - c t b) = x a := congrFun fix a
    rw [← e]; abel
  have proj (i : Fin n) : HasDerivAt (fun t => c t i) (u i) 0 :=
    (ContinuousLinearMap.proj i : Config n d →L[ℝ] Point d).hasFDerivAt.comp_hasDerivAt 0 dc
  exact sub_eq_zero.mp (((proj a).sub (proj b)).unique
    ((hasDerivAt_const 0 (x a - x b)).congr_of_eventuallyEq eq))

theorem InfRigid.local_all (hr : InfRigid G p x) (hp : 1 < p)
    (o : Fin n) : Local G p x := by
  let pin : Config n d →L[ℝ] Point d := ContinuousLinearMap.proj o
  have hd := (all_strict (G := G) (x := x) hp).prodMk pin.hasStrictFDerivAt
  have inj : ∀ u, ((derivAll G p x).prod pin) u = 0 → u = 0 := by
    intro u hu
    have z : ∀ e, rate (weights G p x) u e = 0 := by
      intro e
      have hz : derivAll G p x u e = 0 := congrFun (congrArg Prod.fst hu) e
      rw [deriv_apply] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by linarith)
    funext i
    exact (hr u z i o).trans (show u o = 0 from congrArg Prod.snd hu)
  let align := fun y : Config n d => fun i => y i + (x o - y o)
  have fix : align x = x := by funext i; simp [align]
  have ca : Continuous align := by unfold align; fun_prop
  have lim : Tendsto align (𝓝 x) (𝓝 x) := by
    simpa only [fix] using ca.continuousAt (x := x) |>.tendsto
  have good := lim.eventually (isolate hd inj)
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp good
  refine ⟨U,ho,hx,?_⟩
  intro y hy eq
  have eq' : align y = x := by
    apply hU hy
    apply Prod.ext
    · change measurements G p (align y) = measurements G p x
      funext e
      unfold measurements
      rw [eq (src e) (dst e) e.property.2]
      simp [measureP,align]
    · change y o + (x o - y o) = x o
      abel
  refine ⟨Equiv.addRight (y o - x o), ?_, ?_⟩
  · intro a b
    simp [measureP]
  · intro i
    change x i + (y o - x o) = y i
    have he : y i + (x o - y o) = x i := congrFun eq' i
    rw [← he]
    abel

def MaxRank (G : Graph n) (p : ℝ) (x : Config n d) :=
  ∀ y : Config n d, rowRank G p y ≤ rowRank G p x

theorem MaxRank.transfer (h : MaxRank G p x) {y : Config n d} (hy : InfRigid G p y) :
    InfRigid G p x := by
  have le : LinearMap.ker (rowMap G p y) ≤ LinearMap.ker (rowMap G p x) := by
    intro u hu
    have eq := hy u (congrFun (LinearMap.mem_ker.mp hu))
    apply LinearMap.mem_ker.mpr
    funext e
    change rate (weights G p x) u e = 0
    simp [rate,diff,eq (src e) (dst e)]
  have a := (rowMap G p x).finrank_range_add_finrank_ker
  have b := (rowMap G p y).finrank_range_add_finrank_ker
  have c := Submodule.finrank_mono le
  have r := h y
  unfold rowRank at r
  have e := Submodule.eq_of_le_of_finrank_eq le (by omega)
  intro u hu
  have mem : u ∈ LinearMap.ker (rowMap G p x) := LinearMap.mem_ker.mpr (funext hu)
  rw [← e] at mem
  exact hy u (congrFun (LinearMap.mem_ker.mp mem))

theorem regular_noninteger [Nonempty (Fin n)] (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hx : MaxRank G p x) :
    (Local G p x ↔ InfRigid G p x) ∧ (InfRigid G p x ↔ Packs G d) := by
  refine ⟨⟨fun h => h.infRigid_at_max hp (by simpa using hs 2) (Eventually.of_forall hx),
    fun h => h.local_all hp (Classical.arbitrary _)⟩,InfRigid.packs,?_⟩
  intro ht
  obtain ⟨y,hy⟩ := (nonintegral_infinitesimal hs).mpr ht
  exact hx.transfer hy
end Rigidity
