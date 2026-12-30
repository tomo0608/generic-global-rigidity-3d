import Rigidity.PlaneLaplaceRank
open Module Function Matrix Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {x : Config n 2} {p : ℝ} {L : StressForm G}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def stressTest (L : StressForm G) (p : ℝ) (u : Fin n → ℝ)
    (a v : ι → Fin n → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => laplace L p u (v j) (a i)

theorem stressTest_bound {u : Fin n → ℝ} {a v : ι → Fin n → ℝ}
    (h : (stressTest L p u a v).det ≠ 0) : Fintype.card ι ≤ stressRank L p u := by
  let A := stressOp L p u
  let w : ι → LinearMap.range A := fun j => ⟨A (v j),v j,rfl⟩
  have hi : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have eq : ∑ i, c i • A (v i) = 0 := by
      simpa [w] using congrArg (LinearMap.range A).subtype hc
    have z : (stressTest L p u a v).mulVec c = 0 := by
      funext i
      have q := LinearMap.congr_fun eq (a i)
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at q
      simp only [mulVec,dotProduct,stressTest,of_apply,Pi.zero_apply]
      simpa only [mul_comm] using q
    have inj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((stressTest L p u a v).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
    exact congrFun (inj (z.trans (mulVec_zero _).symm)) j
  exact hi.fintype_card_le_finrank

theorem rank_of_test (eq : Equilibrium p x L) (e : Edge G) (k : Fin 2)
    (nz : ∀ f : Edge G, delta (axis x k) f ≠ 0)
    {a v : Fin (n - cc G - 1) → Fin n → ℝ}
    (h : (stressTest L p (axis x k) a v).det ≠ 0) :
    stressRank L p (axis x k) = n - cc G - 1 := by
  have lo := stressTest_bound h
  rw [Fintype.card_fin] at lo
  have hi := Submodule.finrank_mono (modes_sub eq k nz)
  rw [modes_rank _ e (nz e)] at hi
  have q := (stressOp L p (axis x k)).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at q
  unfold stressRank at *
  omega

open Filter Topology

theorem stressTest_continuous {M : Config n 2 → StressForm G}
    (ct : ∀ f : Config n 2 → Edge G → ℝ, ContinuousAt f x →
      ContinuousAt (fun y => M y (f y)) x)
    (k : Fin 2) (nz : ∀ f : Edge G, delta (axis x k) f ≠ 0)
    (a v : ι → Fin n → ℝ) :
    ContinuousAt (fun y => (stressTest (M y) p (axis y k) a v).det) x := by
  have cd : Continuous (fun m : Matrix ι ι ℝ => m.det) := continuous_id.matrix_det
  apply cd.continuousAt.comp (f := fun y => stressTest (M y) p (axis y k) a v)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [stressTest,of_apply,laplace]
  apply ct
  apply continuousAt_pi.mpr
  intro e
  have t : ContinuousAt (fun y : Config n 2 => delta (axis y k) e) x := by
    unfold delta axis
    fun_prop
  exact ((t.abs.rpow_const (Or.inl (abs_ne_zero.mpr (nz e)))).mul
    continuousAt_const).mul continuousAt_const

theorem stress_interior_of_tests (e : Edge G) {M : Config n 2 → StressForm G}
    (ct : ∀ f : Config n 2 → Edge G → ℝ, ContinuousAt f x →
      ContinuousAt (fun y => M y (f y)) x)
    (eq : ∀ᶠ y in 𝓝 x, Equilibrium p y (M y))
    (nz : ∀ f : Edge G, ∀ k, delta (axis x k) f ≠ 0)
    (tests : ∀ k, ∃ a v : Fin (n - cc G - 1) → Fin n → ℝ,
      (stressTest (M x) p (axis x k) a v).det ≠ 0) :
    x ∈ interior {z | GoodStress G p z} := by
  have nzNear : ∀ᶠ z in 𝓝 x, ∀ f : Edge G, ∀ k, delta (axis z k) f ≠ 0 := by
    refine eventually_all.mpr fun f => eventually_all.mpr fun k => ?_
    have t : ContinuousAt (fun z : Config _ 2 => delta (axis z k) f) x := by
      unfold delta axis
      fun_prop
    exact t.eventually_ne (nz f k)
  have t : ∀ᶠ z in 𝓝 x, ∀ k, ∃ a v : Fin (n - cc G - 1) → Fin n → ℝ,
      (stressTest (M z) p (axis z k) a v).det ≠ 0 := by
    apply eventually_all.mpr
    intro k
    obtain ⟨a,v,h⟩ := tests k
    filter_upwards [(stressTest_continuous ct k (fun f => nz f k) a v).eventually_ne h]
      with z hz using ⟨a,v,hz⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [nzNear,t,eq] with z zn zt ze
  refine ⟨zn,M z,ze,(kernelLine_iff_rank ze e zn).mpr ?_⟩
  intro k
  obtain ⟨a,v,h⟩ := zt k
  exact rank_of_test ze e k (fun f => zn f k) h
end Rigidity.Plane
