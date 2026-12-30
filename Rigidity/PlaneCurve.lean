import Rigidity.PlaneHessian
open Filter Topology Function
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x y : Config n 2} {L : StressForm G}

def coord (G : Graph n) (p : ℝ) (k : Fin 2) (x : Config n 2) (e : Edge G) :=
  |delta (axis x k) e|^p

def KernelLine (L : StressForm G) (p : ℝ) (x : Config n 2) :=
  ∀ k v, (∀ a, laplace L p (axis x k) v a = 0) →
    ∃ c : ℝ, ∀ e : Edge G, delta v e = c * delta (axis x k) e

lemma tangent_kernel (hp : 1 < p) {q : ℝ → Config n 2} {u : Config n 2}
    (dq : HasDerivAt q u 1) (stress : ∀ᶠ t in 𝓝 (1:ℝ), Equilibrium p (q t) L)
    (nz : ∀ e : Edge G, ∀ k, delta (axis (q 1) k) e ≠ 0) (k : Fin 2) (a : Fin n → ℝ) :
    laplace L p (axis (q 1) k) (axis u k) a = 0 := by
  have dk : HasDerivAt (fun t => axis (q t) k) (axis u k) 1 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (hasDerivAt_pi.mp dq i) k
  have d := force_deriv (p := p) L a dk (fun e => nz e k)
  have zero : HasDerivAt (fun t => force L p (axis (q t) k) a) 0 1 := by
    apply (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [stress] with t ht using force_zero ht k a
  exact (mul_eq_zero.mp (d.unique zero)).resolve_left (sub_ne_zero.mpr hp.ne')

lemma slope_mul_self (hp : 1 < p) (a : ℝ) : slopeP p a * a = |a|^p := by
  by_cases ha : a = 0
  · simp [ha,Real.zero_rpow (show p ≠ 0 by linarith)]
  have h := Real.rpow_add_one (abs_ne_zero.mpr ha) (p-1)
  rw [sub_add_cancel] at h
  rw [h]
  unfold slopeP
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h,if_pos h]; ring
  · rw [abs_of_pos h,if_neg (not_lt_of_ge h.le),one_mul]

lemma rate_plane (hp : 1 < p) {u : Config n 2} (c : Fin 2 → ℝ)
    (hc : ∀ k, ∀ e : Edge G, delta (axis u k) e = c k * delta (axis x k) e) :
    rowMap G p x u = c 0 • coord G p 0 x + c 1 • coord G p 1 x := by
  funext e
  have term (k) : weights G p x (e,k) * diff u (e,k) = c k * coord G p k x e := by
    change slopeP p (delta (axis x k) e) * delta (axis u k) e = _
    rw [hc,mul_left_comm,slope_mul_self hp]
    rfl
  change rate _ _ _ = _
  simp only [rate,term,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem curve_plane (hp : 1 < p) {q : ℝ → Config n 2} {u : Config n 2}
    (dq : HasDerivAt q u 1) (stress : ∀ᶠ t in 𝓝 (1:ℝ), Equilibrium p (q t) L)
    (nz : ∀ e : Edge G, ∀ k, delta (axis (q 1) k) e ≠ 0)
    (line : KernelLine L p (q 1)) :
    ∃ a b : ℝ, derivAll G p (q 1) u = a • coord G p 0 (q 1) + b • coord G p 1 (q 1) := by
  choose c hc using fun k => line k _ (tangent_kernel hp dq stress nz k)
  refine ⟨p * c 0,p * c 1,?_⟩
  have eq : derivAll G p (q 1) u = p • rowMap G p (q 1) u := funext (deriv_apply _)
  rw [eq,rate_plane hp c hc,smul_add,smul_smul,smul_smul]
end Rigidity.Plane
