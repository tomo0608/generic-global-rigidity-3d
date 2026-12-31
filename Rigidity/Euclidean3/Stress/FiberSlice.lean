module

public import Rigidity.Euclidean3.Stress.FiberDerivative
public import Rigidity.Euclidean3.Stress.PinnedDimension
public import Rigidity.Euclidean3.Stress.Orbit

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


open Module
lemma base_mem (s : Stress G V p M) (A : Slots G V) (o : Fin n) :
    pinAt V o p ∈ fiber A M o p :=
  ⟨pin_mem s o s.coordinate,congrArg (pick A) (pin_lengths G V o p)⟩

lemma base_dim (g : Parameterized G V p M) (c : Chart (tangent G V p M) S)
    (size : 5 ≤ V.card) (hg : GGR G V) (ho : o ∈ V) :
    finrank ℝ (pinnedSpace M V o) = S.card + 3 := by
  have m := pin_mem g.2.1 o g.2.1.coordinate
  have l := rot_lower G m (pinned_span g.1 (by omega) o)
  have u := upper g.1 (hg.rigid size) M ho
  have h := (derivative G V M o (pinAt V o p)).finrank_range_add_finrank_ker
  rw [pinned_range g.2.1,← c.card,le_antisymm u l] at h
  exact h.symm

lemma fiber_span (s : Stress G V p M) (ho : o ∈ V) (h : q ∈ fiber A M o p)
    (big : 12 ≤ finrank ℝ (pinnedSpace M V o))
    (dim : finrank ℝ (pinnedSpace M V o) = A.card + 4)
    (sur : Function.Surjective (projected A M o q)) : FullSpan V q := by
  have t : Stress G V 0 M := ⟨s.symm,s.support,s.constant,fun _ => M.mulVec_zero⟩
  apply deficient_rank t ho h.1 big
  have sub : LinearMap.ker (derivative G V M o q) ≤ LinearMap.ker (projected A M o q) :=
    fun _ z => LinearMap.mem_ker.mpr (by rw [projected,LinearMap.comp_apply,
      LinearMap.mem_ker.mp z,map_zero])
  have e := (projected A M o q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_coe,dim] at e
  exact (Submodule.finrank_mono sub).trans (Nat.add_left_cancel e).le

lemma slice (dim : finrank ℝ (pinnedSpace M V o) = A.card + 4)
    (sur : ∀ x ∈ fiber A M o p, Function.Surjective (projected A M o x)) :
    OrbitSlice (fiber A M o p) := by
  intro x hx L cut
  let D := pinnedSpace M V o
  let f : D → (A → ℝ) × Point 3 := fun y => (measure A y.val,L y.val)
  let b := (measure A p,L x)
  let d := (df A M o x).prod (L.toContinuousLinearMap.comp D.subtypeL)
  let u : {y : D | f y = b} := ⟨⟨x,hx.1⟩,Prod.ext hx.2 rfl⟩
  have hd : HasStrictFDerivAt f d u.val :=
    (strict A u.val).prodMk (L.toContinuousLinearMap.comp D.subtypeL).hasStrictFDerivAt
  have sd : Function.Surjective d.toLinearMap := gauge_surj hx.1 L cut (sur x hx)
  have e := d.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sd,finrank_top,finrank_prod,finrank_pi,Fintype.card_coe,
    show finrank ℝ (Point 3) = 3 by simp [Point],dim] at e
  have line := implicit_line (x := u) hd sd (show finrank ℝ (LinearMap.ker d.toLinearMap) = 1 from Nat.add_left_cancel (n := A.card + 3) e)
  let H : {y : D | f y = b} ≃ₜ {y | y ∈ fiber A M o p ∧ L y = L x} := {
    toFun y := ⟨y.val.val,⟨y.val.property,congrArg Prod.fst y.property⟩,congrArg Prod.snd y.property⟩
    invFun y := ⟨⟨y.val,y.property.1.1⟩,Prod.ext y.property.1.2 y.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact line.map H.continuous H.isOpenMap Filter.univ_mem H.injective.injOn

end Rigidity.E3.GHT
