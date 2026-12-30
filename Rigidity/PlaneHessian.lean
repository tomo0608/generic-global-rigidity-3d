import Rigidity.PlaneStress
open Filter Topology
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

def delta (u : Fin n → ℝ) (e : Edge G) := u (src e) - u (dst e)
def axis (x : Config n 2) (k : Fin 2) (i : Fin n) := x i k

def force (L : StressForm G) (p : ℝ) (u a : Fin n → ℝ) :=
  L (fun e => slopeP p (delta u e) * delta a e)

def laplace (L : StressForm G) (p : ℝ) (u v a : Fin n → ℝ) :=
  L (fun e => |delta u e|^(p-2) * delta v e * delta a e)

lemma force_zero {L : StressForm G} (h : Equilibrium p x L) (k : Fin 2) (a : Fin n → ℝ) :
    force L p (axis x k) a = 0 := by
  let u : Config n 2 := fun i j => if j = k then a i else 0
  have e : rowMap G p x u = fun e : Edge G => slopeP p (delta (axis x k) e) * delta a e := by
    funext e
    change rate _ u e = _
    rw [rate,Finset.sum_eq_single k]
    · simp [weights,diff,u,axis,delta,slopeP]
    · intro j _ hj
      simp [diff,u,hj]
    · simp
  exact (congrArg L e.symm).trans (h u)

lemma slope_factor {a : ℝ} (ha : a ≠ 0) (p : ℝ) :
    |a|^(p-2) * a = slopeP p a := by
  unfold slopeP
  rw [show p - 1 = p - 2 + 1 by ring,Real.rpow_add_one (abs_ne_zero.mpr ha)]
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h,if_pos h]; ring
  · rw [abs_of_pos h,if_neg (not_lt_of_ge h.le),one_mul]

lemma laplace_axis {L : StressForm G} (h : Equilibrium p x L) (k : Fin 2)
    (nz : ∀ e : Edge G, delta (axis x k) e ≠ 0) (a : Fin n → ℝ) :
    laplace L p (axis x k) (axis x k) a = 0 := by
  unfold laplace
  simp_rw [fun e => slope_factor (nz e) p]
  exact force_zero h k a

lemma slope_deriv {a : ℝ} (ha : a ≠ 0) (p : ℝ) :
    HasDerivAt (slopeP p) ((p-1) * |a|^(p-2)) a := by
  rcases lt_or_gt_of_ne ha with h|h
  · have d := (((hasDerivAt_id' a).neg).rpow_const (p := p-1)
      (.inl (neg_ne_zero.mpr ha))).neg
    rw [abs_of_neg h]
    refine HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ => -((-y)^(p-1))) ?_ ?_
    · convert d using 1
      rw [show p-1-1 = p-2 by ring]
      ring
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [slopeP,hy,abs_of_neg hy]
  · have d := (hasDerivAt_id' a).rpow_const (p := p-1) (.inl ha)
    rw [abs_of_pos h]
    refine HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ => y^(p-1)) ?_ ?_
    · simpa only [one_mul,show p-1-1 = p-2 by ring] using d
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [slopeP,not_lt_of_ge hy.le,abs_of_pos hy]

lemma force_deriv (L : StressForm G) (a : Fin n → ℝ) {u : ℝ → Fin n → ℝ}
    {v : Fin n → ℝ} {t : ℝ} (du : HasDerivAt u v t)
    (nz : ∀ e : Edge G, delta (u t) e ≠ 0) :
    HasDerivAt (fun s => force L p (u s) a) ((p-1) * laplace L p (u t) v a) t := by
  let f := fun s (e : Edge G) => slopeP p (delta (u s) e) * delta a e
  let b := fun e : Edge G => |delta (u t) e|^(p-2) * delta v e * delta a e
  have df : HasDerivAt f ((p-1) • b) t := by
    apply hasDerivAt_pi.mpr
    intro e
    have dd : HasDerivAt (fun s => delta (u s) e) (delta v e) t :=
      (hasDerivAt_pi.mp du (src e)).sub (hasDerivAt_pi.mp du (dst e))
    convert ((slope_deriv (nz e) p).comp t dd).mul_const (delta a e) using 1
    simp only [Pi.smul_apply,smul_eq_mul,b]
    ring
  have dl := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t df
  change HasDerivAt _ (L ((p-1) • b)) _ at dl
  rw [map_smul,smul_eq_mul] at dl
  exact dl
end Rigidity.Plane
