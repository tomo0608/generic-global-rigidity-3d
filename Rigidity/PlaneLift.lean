import Rigidity.PlaneBad
open scoped Classical
open Function Filter Topology
noncomputable section
namespace Rigidity.Plane
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Lift the comparison of two regular fibers, preserving the kernel coordinates
up to a fixed translation. -/
theorem lift_fiber {f : E → F} {x y : E} {D : E →L[ℝ] F}
    (hf : ContDiffAt ℝ 1 f x) (hd : HasFDerivAt f D x) (sur : Surjective D)
    (eq : f x = f y)
    (reg : ∀ᶠ z in 𝓝 y, ∃ B : E →L[ℝ] F, HasFDerivAt f B z ∧ ∀ v, B v = 0 → D v = 0) :
    ∃ H : E → E, H y = x ∧ (f ∘ H =ᶠ[𝓝 y] f) ∧
      ∀ᶠ z in 𝓝 y, ∃ A : E →L[ℝ] E, HasFDerivAt H A z ∧ Surjective A := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨L,hl⟩ := LinearMap.exists_rightInverse_of_surjective D.toLinearMap
    (LinearMap.range_eq_top.mpr sur)
  let R := L.toContinuousLinearMap
  have dr (z) : D (R z) = z := LinearMap.congr_fun hl z
  let A := fun z => R (f z) + z - R (D z)
  have da : HasFDerivAt A (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
    have h := ((R.hasFDerivAt.comp x hd).add (hasFDerivAt_id x)).sub
      (R.comp D).hasFDerivAt
    rw [add_sub_cancel_left] at h
    exact h
  have ca : ContDiffAt ℝ 1 A x :=
    ((R.contDiff.contDiffAt.comp x hf).add contDiffAt_id).sub (R.comp D).contDiff.contDiffAt
  have ha := ca.hasStrictFDerivAt' da le_rfl
  let b := ca.localInverse da le_rfl
  let T := fun z => A z + (A x - A y)
  have ty : T y = A x := by unfold T; abel
  have fa (z) : D (A z) = f z := by simp [A,dr]
  have ft (z) : D (T z) = f z := by simp [T,fa,eq]
  have dt (z) (B : E →L[ℝ] F) (h : HasFDerivAt f B z) :
      HasFDerivAt T (R.comp B + ContinuousLinearMap.id ℝ E - R.comp D) z :=
    (((R.hasFDerivAt.comp z h).add (hasFDerivAt_id z)).sub
      (R.comp D).hasFDerivAt).add_const _
  obtain ⟨B,hB,_⟩ := reg.self_of_nhds
  have tt : Tendsto T (𝓝 y) (𝓝 (A x)) := ty ▸ (dt y B hB).continuousAt.tendsto
  let H := b ∘ T
  have th : Tendsto H (𝓝 y) (𝓝 x) := ha.localInverse_tendsto.comp tt
  have inv : A ∘ H =ᶠ[𝓝 y] T := tt.eventually ha.eventually_right_inverse
  refine ⟨H,?_,?_,?_⟩
  · change b (T y) = x
    rw [ty]
    exact ha.localInverse_apply_image
  · filter_upwards [inv] with z hz
    exact (fa (H z)).symm.trans ((congrArg D hz).trans (ft z))
  · have cb : ContDiffAt ℝ 1 b (A x) := ca.to_localInverse da le_rfl
    filter_upwards [reg, tt.eventually (cb.eventually (by simp)),
      th.eventually (ca.eventually (by simp)),eventually_eventually_nhds.mpr inv] with z rz bz az ez
    obtain ⟨P,hP,ker⟩ := rz
    have dH : DifferentiableAt ℝ H z :=
      (bz.differentiableAt le_rfl).comp z (dt z P hP).differentiableAt
    refine ⟨_,dH.hasFDerivAt,LinearMap.surjective_of_injective
      (f := (fderiv ℝ H z).toLinearMap) ?_⟩
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have ident := (((az.differentiableAt le_rfl).hasFDerivAt).comp z dH.hasFDerivAt).unique
      ((dt z P hP).congr_of_eventuallyEq ez)
    change fderiv ℝ H z v = 0 at hv
    have h := DFunLike.congr_fun ident v
    simp only [ContinuousLinearMap.comp_apply,hv,map_zero,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply] at h
    have q := congrArg D h
    simp only [map_zero,map_sub,map_add,dr,add_sub_cancel_right] at q
    simpa [q.symm,ker v q.symm] using h.symm
end Rigidity.Plane

namespace Rigidity.Plane
variable {n : ℕ} {G D : Graph n} {p : ℝ} {x y : Config n 2}

def BasisAt (D G : Graph n) (p : ℝ) (x : Config n 2) :=
  IndependentAt D p x ∧ ∀ u, rowMap D p x u = 0 → ∀ e : Edge G, u (src e) = u (dst e)

theorem BasisAt.transfer (h : BasisAt D G p x) (le : D ≤ G)
    (hy : IndependentAt D p y) : BasisAt D G p y := by
  have sub : LinearMap.ker (rowMap D p x) ≤ LinearMap.ker (rowMap D p y) := by
    intro u hu
    apply LinearMap.mem_ker.mpr
    funext e
    have q : u (src e) = u (dst e) :=
      h.2 u (LinearMap.mem_ker.mp hu) ⟨e.val,e.property.1,le e.property.2⟩
    change rate (weights D p y) u e = 0
    simp [rate,diff,q]
  have eq : rowRank D p x = rowRank D p y :=
    (independent_rank.mp h.1).trans (independent_rank.mp hy).symm
  unfold rowRank at eq
  have a := (rowMap D p x).finrank_range_add_finrank_ker
  have b := (rowMap D p y).finrank_range_add_finrank_ker
  have k := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  exact ⟨hy,fun u hu => h.2 u (LinearMap.mem_ker.mp (k.symm ▸
    (show u ∈ LinearMap.ker (rowMap D p y) from LinearMap.mem_ker.mpr hu)))⟩

theorem BasisAt.lift (h : BasisAt D G p x) (le : D ≤ G) (hp : 1 < p)
    (hy : IndependentAt D p y) (eq : measurements D p x = measurements D p y) :
    ∃ H : Config n 2 → Config n 2, H y = x ∧
      (measurements D p ∘ H =ᶠ[𝓝 y] measurements D p) ∧
      ∀ᶠ z in 𝓝 y, ∃ A : Config n 2 →L[ℝ] Config n 2, HasFDerivAt H A z ∧ Surjective A := by
  have sur : Surjective (derivAll D p x) := by
    intro v
    obtain ⟨w,hw⟩ := fullRows_iff_surjective.mp h.1 (fun e => v e / p)
    refine ⟨w,?_⟩
    funext e
    rw [deriv_apply,hw]
    exact mul_div_cancel₀ _ (by linarith)
  apply lift_fiber (all_smooth hp) (all_strict hp).hasFDerivAt sur eq
  filter_upwards [independent_open hp hy] with z hz
  refine ⟨_,(all_strict hp).hasFDerivAt,?_⟩
  intro v hv
  have k : rowMap D p z v = 0 := by
    funext e
    have q : derivAll D p z v e = 0 := congrFun hv e
    rw [deriv_apply] at q
    exact (mul_eq_zero.mp q).resolve_left (by linarith)
  funext e
  have q : v (src e) = v (dst e) :=
    (h.transfer le hz).2 v k ⟨e.val,e.property.1,le e.property.2⟩
  simp [deriv_apply,rate,diff,q]
end Rigidity.Plane

namespace Rigidity.Plane
open SimpleGraph
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

theorem basis_delete (hc : ForestCircuit G 2) (e : Edge G) (hx : Universal p x) :
    BasisAt (G.deleteEdges {s(src e,dst e)}) G p x := by
  have ind := hx _ (hc.delete e)
  have span : Spans (G.deleteEdges {s(src e,dst e)}) G p x := by
    apply spans_of_rank (deleteEdges_le _)
    rw [independent_rank.mp ind]
    have a := delete_count e
    have b := (hc.rank hx e).1
    omega
  exact ⟨ind,fun u hu f => hc.lock hx (span u (congrFun hu)) f.property.2⟩
end Rigidity.Plane
