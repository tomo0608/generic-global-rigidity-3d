import Rigidity.PlaneAxis
open Filter Topology Function Module
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x y : Config n 2}

lemma matches_of_coord (σ : Equiv.Perm (Fin 2))
    (h : ∀ k, coord G p k y = coord G p (σ k) x) : Matches G p x y σ := by
  intro k i j hij
  rcases lt_or_gt_of_ne hij.ne with lt|gt
  · exact congrFun (h k) ⟨(i,j),lt,hij⟩
  · rw [abs_sub_comm (y i k),abs_sub_comm (x i (σ k))]
    exact congrFun (h k) ⟨(j,i),gt,hij.symm⟩

lemma matches_of_pair (h :
    (coord G p 0 y = coord G p 0 x ∧ coord G p 1 y = coord G p 1 x) ∨
    (coord G p 0 y = coord G p 1 x ∧ coord G p 1 y = coord G p 0 x)) :
    ∃ σ, Matches G p x y σ := by
  rcases h with h|h
  · refine ⟨Equiv.refl _,matches_of_coord _ ?_⟩
    intro k
    fin_cases k
    · exact h.1
    · exact h.2
  · refine ⟨Equiv.swap 0 1,matches_of_coord _ ?_⟩
    intro k
    fin_cases k
    · simpa using h.1
    · simpa using h.2

lemma zero_block (hp : 1 < p) (k : Fin 2) (h : coord G p k y = 0) :
    block G p k y = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  funext e
  have he : delta (axis y k) e = 0 := by
    by_contra ne
    exact (Real.rpow_pos_of_pos (abs_pos.mpr ne) p).ne' (congrFun h e)
  change derivAll G p (project k y) (project k u) e = 0
  have dz : diff (project k y) (e,0) = 0 := he
  rw [deriv_apply]
  simp [rate,weights,dz,Real.zero_rpow (sub_ne_zero.mpr hp.ne')]

def GoodStress (G : Graph n) (p : ℝ) (x : Config n 2) :=
  (∀ e : Edge G, ∀ k, delta (axis x k) e ≠ 0) ∧
  ∃ L : StressForm G, Equilibrium p x L ∧ KernelLine L p x

def Branch (G : Graph n) (p : ℝ) (H : Config n 2 → Config n 2) (y : Config n 2) :=
  (∀ᶠ z in 𝓝 y, ∃ A : Config n 2 →L[ℝ] Config n 2, HasFDerivAt H A z ∧ Surjective A) ∧
    measurements G p ∘ H =ᶠ[𝓝 y] measurements G p

theorem branch_recovery (hp : 1 < p) {H : Config n 2 → Config n 2}
    (h : Branch G p H y) (sat : Saturated G p (H y)) (e : Edge G)
    (good : ∀ᶠ z in 𝓝 y, GoodStress G p (H z)) :
    ∃ σ, Matches G p (H y) y σ := by
  obtain ⟨A,dA,sA⟩ := h.1.self_of_nhds
  let B := fun k => (block G p k (H y)).comp A
  have deriv (k) : HasFDerivAt (coord G p k ∘ H) (B k) y :=
    (coord_deriv G hp k (H y)).comp y dA
  have eq : ∀ᶠ z in 𝓝 y, coord G p 0 z + coord G p 1 z =
      (coord G p 0 ∘ H) z + (coord G p 1 ∘ H) z := by
    filter_upwards [h.2] with z hz
    rw [comp_apply,comp_apply,coord_sum,coord_sum]
    exact hz.symm
  have ds : B 0 + B 1 = derivAll G p y := by
    apply ((deriv 0).add (deriv 1)).unique
    apply (all_strict hp).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [h.2] with z hz
    exact (coord_sum G p (H z)).trans hz
  have ran : LinearMap.range (rowMap G p y) = LinearMap.range (rowMap G p (H y)) := by
    ext r
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨A u,row_chain hp dA h.2 u⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := sA u
      exact ⟨v,(row_chain hp dA h.2 v).symm⟩
  obtain ⟨i,j,hij⟩ := axis_minor hp sat e (good.self_of_nhds.1 e)
  have ne : i ≠ j := by rintro rfl; exact hij (sub_eq_zero.mpr (mul_comm _ _))
  have size := two_edges_bound i j ne
  have rank : finrank ℝ (LinearMap.range (B 0 + B 1).toLinearMap) = (n - cc G)*2 := by
    rw [ds,deriv_range G hp,ran]
    exact sat.rank
  have gap (k) : finrank ℝ (LinearMap.range (block G p k y).toLinearMap) + 1 <
      finrank ℝ (LinearMap.range (B 0 + B 1).toLinearMap) := by
    have := block_bound G hp y k
    omega
  have nz (k) : coord G p k y ≠ 0 := by
    intro hz
    have b := zero_block hp k hz
    rw [ds,← block_sum G hp y] at gap
    fin_cases k
    · have := gap 1
      simp only [Fin.zero_eta] at b
      rw [b,zero_add] at this
      omega
    · have := gap 0
      change block G p 1 y = 0 at b
      rw [b,add_zero] at this
      omega
  apply matches_of_pair
  refine unmixed_of_span (deriv 0) (deriv 1) (coord_deriv G hp 0 y) (coord_deriv G hp 1 y)
    i j hij ?_ eq (nz 0) (nz 1) (block_self G hp y 0) (block_self G hp y 1) (gap 0) (gap 1) ?_
  · filter_upwards [good,eventually_eventually_nhds.mpr h.1,eventually_eventually_nhds.mpr h.2]
      with z gz bz ez
    obtain ⟨nonzero,L,stress,line⟩ := gz
    exact comparison_plane hp bz ez stress nonzero line
  · intro z
    obtain ⟨l,r,hl,hl',hr,hr'⟩ := block_split G p (H y) (A z)
    obtain ⟨a,ha⟩ := sA l
    obtain ⟨b,hb⟩ := sA r
    refine ⟨a,b,?_⟩
    simp only [B,ContinuousLinearMap.comp_apply,ha,hb]
    exact ⟨hl,hl',hr,hr'⟩
end Rigidity.Plane
