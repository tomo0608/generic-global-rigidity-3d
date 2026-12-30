import Rigidity.PlaneCurve
open Function Filter Topology
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x y : Config n 2} {L : StressForm G}

def stretch (y : Config n 2) (t : ℝ) : Config n 2 := fun i k =>
  if k = 0 then t * y i k else y i k

def first (y : Config n 2) : Config n 2 := fun i k => if k = 0 then y i k else 0

lemma stretch_one (y : Config n 2) : stretch y 1 = y := by funext i k; simp [stretch]

lemma stretch_deriv (y : Config n 2) : HasDerivAt (stretch y) (first y) 1 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro k
  by_cases h : k = 0
  · simpa [stretch,first,h] using (hasDerivAt_id' (1:ℝ)).mul_const (y i 0)
  · simp only [stretch,first,if_neg h]
    exact hasDerivAt_const _ _

lemma stretch_stress (h : Equilibrium p y L) {t : ℝ} (ht : 0 < t) :
    Equilibrium p (stretch y t) L := by
  intro u
  let v := stretch u (t^(p-1))
  have e : rowMap G p (stretch y t) u = rowMap G p y v := by
    funext i
    change rate (weights G p (stretch y t)) u i = rate (weights G p y) v i
    unfold rate
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0
    · simp only [weights,diff,v,stretch,if_pos hk,← mul_sub,abs_mul,abs_of_pos ht,
        Real.mul_rpow ht.le (abs_nonneg _),show ∀ a : ℝ, t * a < 0 ↔ a < 0 from fun a =>
          ⟨fun h => lt_of_not_ge (fun h1 => not_le_of_gt h (mul_nonneg ht.le h1)),mul_neg_of_pos_of_neg ht⟩]
      ring
    · simp [weights,diff,v,stretch,hk]
  rw [e,h v]

lemma row_chain (hp : 1 < p) {H : Config n 2 → Config n 2}
    {A : Config n 2 →L[ℝ] Config n 2} (dh : HasFDerivAt H A y)
    (eq : measurements G p ∘ H =ᶠ[𝓝 y] measurements G p) (u : Config n 2) :
    rowMap G p (H y) (A u) = rowMap G p y u := by
  have d := ((all_strict (G := G) (x := H y) hp).hasFDerivAt.comp y dh).unique
    ((all_strict (G := G) (x := y) hp).hasFDerivAt.congr_of_eventuallyEq eq)
  have e := DFunLike.congr_fun d u
  funext i
  apply mul_left_cancel₀ (show p ≠ 0 by linarith)
  simpa only [ContinuousLinearMap.comp_apply,deriv_apply] using congrFun e i

theorem comparison_plane (hp : 1 < p) {H : Config n 2 → Config n 2}
    (branch : ∀ᶠ z in 𝓝 y, ∃ A : Config n 2 →L[ℝ] Config n 2,
      HasFDerivAt H A z ∧ Surjective A)
    (eq : measurements G p ∘ H =ᶠ[𝓝 y] measurements G p)
    (hL : Equilibrium p (H y) L)
    (nz : ∀ e : Edge G, ∀ k, delta (axis (H y) k) e ≠ 0)
    (line : KernelLine L p (H y)) :
    ∃ a b : ℝ, coord G p 0 y = a • coord G p 0 (H y) + b • coord G p 1 (H y) := by
  obtain ⟨A,dA,_⟩ := branch.self_of_nhds
  have sy : Equilibrium p y L := by
    intro u
    rw [← row_chain hp dA eq u,hL]
  have tend : Tendsto (stretch y) (𝓝 1) (𝓝 y) := by
    simpa only [stretch_one] using (stretch_deriv y).continuousAt.tendsto
  have st : ∀ᶠ t in 𝓝 (1:ℝ), Equilibrium p (H (stretch y t)) L := by
    filter_upwards [tend.eventually branch,tend.eventually (eventually_eventually_nhds.mpr eq),
      lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht he pos
    obtain ⟨B,dB,sB⟩ := ht
    intro u
    obtain ⟨v,rfl⟩ := sB u
    rw [row_chain hp dB he v]
    exact stretch_stress sy pos v
  have d : HasDerivAt (H ∘ stretch y) (A (first y)) 1 :=
    (show HasFDerivAt H A (stretch y 1) by rwa [stretch_one]).comp_hasDerivAt 1 (stretch_deriv y)
  have pl := curve_plane (G := G) hp d st (by simpa only [comp_apply,stretch_one] using nz)
    (by simpa only [comp_apply,stretch_one] using line)
  simp only [comp_apply,stretch_one] at pl
  obtain ⟨a,b,hab⟩ := pl
  have rate : rowMap G p y (first y) = coord G p 0 y := by
    have e := rate_plane (G := G) (x := y) (u := first y) hp ![1,0]
      (by intro k i; fin_cases k <;> simp [delta,axis,first])
    simpa using e
  have de : derivAll G p (H y) (A (first y)) = p • coord G p 0 y := by
    rw [← rate,← row_chain hp dA eq]
    exact funext (deriv_apply _)
  rw [de] at hab
  refine ⟨p⁻¹*a,p⁻¹*b,?_⟩
  rw [← smul_smul,← smul_smul,← smul_add,← hab,inv_smul_smul₀ (by linarith : p ≠ 0)]
end Rigidity.Plane
