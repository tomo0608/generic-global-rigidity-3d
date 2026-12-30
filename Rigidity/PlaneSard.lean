import Rigidity.PlaneSheet
import Mathlib.MeasureTheory.Function.Jacobian
open Set Function MeasureTheory SimpleGraph
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G D : Graph n} {p : ℝ} {x : Config n 2}

theorem BasisAt.critical_null (h : BasisAt D G p x) (le : D ≤ G) (hp : 1 < p) :
    Measure.addHaar (criticalValues D 2 p) = 0 := by
  let F := measurements D p (d := 2)
  let B := derivAll D p x
  obtain ⟨R,_,diffP,norm⟩ := h.normalization hp
  let P := R.comp B
  let g := F ∘ R
  let J := fun t => (derivAll D p (R t)).comp R
  let S := {t | ¬ IndependentAt D p (R t)}
  have null : Measure.addHaar (g '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := J)
    · intro t _
      exact ((all_strict hp).hasFDerivAt.comp t R.hasFDerivAt).hasFDerivWithinAt
    intro t ht
    by_contra nz
    let E := LinearMap.equivOfDetNeZero (J t).toLinearMap nz
    apply ht
    apply fullRows_iff_surjective.mpr
    intro v
    obtain ⟨u,hu⟩ := E.surjective (fun e => p * v e)
    refine ⟨R u,?_⟩
    funext e
    have q : derivAll D p (R t) (R u) e = p * v e := congrFun hu e
    rw [deriv_apply] at q
    exact mul_left_cancel₀ (show p ≠ 0 by linarith) q
  apply measure_mono_null _ null
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨B z,?_,norm D le z⟩
  change ¬ IndependentAt D p (P z)
  have eq : weights D p (P z) = weights D p z := by
    funext i
    have w : diff (P z) i = diff z i :=
      congrFun (diffP z ⟨i.1.val,i.1.property.1,le i.1.property.2⟩) i.2
    simp only [weights,w]
  unfold IndependentAt
  rw [eq]
  exact hz

theorem BasisAt.critical_empty (h : BasisAt D G p x) (le : D ≤ G) (hp : 1 < p) :
    interior (criticalValues D 2 p) = ∅ := by
  by_contra ne
  have pos := isOpen_interior.measure_pos Measure.addHaar (nonempty_iff_ne_empty.mpr ne)
  exact pos.ne' (measure_mono_null interior_subset (h.critical_null le hp))

theorem circuit_select (hp : 1 < p) (hne : p ≠ 2) (hc : ForestCircuit G 2)
    (e : Edge G) : SelectBranch G p := by
  obtain ⟨a,ha⟩ := (dense_universal n hp hne).nonempty
  exact circuit_selection hp hne hc e ((basis_delete hc e ha).critical_empty (deleteEdges_le _) hp)

theorem global_of_stress (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (stress : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 →
      Dense (interior {z : Config n 2 | GoodStress C p z})) : Global G p x := by
  exact global_of_stress_and_selection hp hne hx two red
    (fun _ _ hc e => circuit_select hp hne hc e) stress
end Rigidity.Plane
