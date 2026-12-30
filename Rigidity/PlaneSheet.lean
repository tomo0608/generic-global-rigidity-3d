import Rigidity.PlaneLift
open Function Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G D : Graph n} {p : ℝ} {x : Config n 2}

def Sheet (D G : Graph n) (p : ℝ) (V : Set (Config n 2)) :=
  ∀ a ∈ V, ∀ b ∈ V, measurements D p a = measurements D p b →
    measurements G p a = measurements G p b

theorem BasisAt.normalization (h : BasisAt D G p x) (hp : 1 < p) :
    ∃ R : (Edge D → ℝ) →L[ℝ] Config n 2,
      (∀ t, derivAll D p x (R t) = t) ∧
      (∀ z (e : Edge G), R (derivAll D p x z) (src e) - R (derivAll D p x z) (dst e) =
        z (src e) - z (dst e)) ∧
      ∀ C : Graph n, C ≤ G → ∀ z, measurements C p (R (derivAll D p x z)) = measurements C p z := by
  let B := derivAll D p x
  have sur : Surjective B := by
    intro v
    obtain ⟨w,hw⟩ := fullRows_iff_surjective.mp h.1 (fun e => v e / p)
    refine ⟨w,?_⟩
    funext e
    rw [show B = derivAll D p x from rfl,deriv_apply,hw]
    exact mul_div_cancel₀ _ (by linarith)
  obtain ⟨L,hl⟩ := LinearMap.exists_rightInverse_of_surjective B.toLinearMap
    (LinearMap.range_eq_top.mpr sur)
  let R := L.toContinuousLinearMap
  have dr (z) : B (R z) = z := LinearMap.congr_fun hl z
  let P := R.comp B
  have diffP (z : Config n 2) (e : Edge G) :
      P z (src e) - P z (dst e) = z (src e) - z (dst e) := by
    have k : rowMap D p x (P z - z) = 0 := by
      have t : B (P z - z) = 0 := by rw [map_sub,show P z = R (B z) from rfl,dr,sub_self]
      funext i
      have q : derivAll D p x (P z - z) i = 0 := congrFun t i
      rw [deriv_apply] at q
      exact (mul_eq_zero.mp q).resolve_left (by linarith)
    have a := h.2 _ k e
    simp only [Pi.sub_apply] at a
    rw [sub_eq_iff_eq_add.mp a]; abel
  have norm (C : Graph n) (sub : C ≤ G) (z : Config n 2) :
      measurements C p (P z) = measurements C p z := by
    funext e
    unfold measurements measureP
    apply Finset.sum_congr rfl
    intro k _
    have a : P z (src e) k - P z (dst e) k = z (src e) k - z (dst e) k :=
      congrFun (diffP z ⟨e.val,e.property.1,sub e.property.2⟩) k
    rw [a]
  exact ⟨R,dr,diffP,norm⟩

theorem BasisAt.sheet (h : BasisAt D G p x) (le : D ≤ G) (hp : 1 < p) :
    ∃ V ∈ 𝓝 x, Sheet D G p V := by
  let F := measurements D p (d := 2)
  let B := derivAll D p x
  obtain ⟨R,dr,_,norm⟩ := h.normalization hp
  let P := R.comp B
  change ∀ t, B (R t) = t at dr
  change ∀ C : Graph n, C ≤ G → ∀ z, measurements C p (P z) = measurements C p z at norm
  let A := fun z => R (F z) + z - P z
  have da : HasStrictFDerivAt A (ContinuousLinearEquiv.refl ℝ (Config n 2) : Config n 2 →L[ℝ] Config n 2) x := by
    have q := ((R.hasStrictFDerivAt.comp x (all_strict (G := D) hp)).add
      (hasStrictFDerivAt_id x)).sub P.hasStrictFDerivAt
    change HasStrictFDerivAt A (P + ContinuousLinearMap.id ℝ _ - P) x at q
    rw [add_sub_cancel_left] at q
    exact q
  let T := fun z => P z + (x - P x)
  have tx : T x = x := by unfold T; abel
  have tt : Tendsto T (𝓝 x) (𝓝 x) := by
    conv_rhs => rw [← tx]
    exact (show ContinuousAt T x from (P.continuous.add continuous_const).continuousAt).tendsto
  have same (C : Graph n) (sub : C ≤ G) (z) :
      measurements C p (T z) = measurements C p z := by
    have pt : P (T z) = P z := by
      simp [T,P,dr]
    rw [← norm C sub (T z),pt,norm C sub z]
  have atz (z) : A (T z) = R (F z) + (x - P x) := by
    have pt : P (T z) = P z := by simp [T,P,dr]
    unfold A F
    rw [same D le z,pt]
    unfold T
    abel
  let V := {z | da.localInverse A (ContinuousLinearEquiv.refl ℝ (Config n 2)) x (A (T z)) = T z}
  refine ⟨V,tt.eventually da.eventually_left_inverse,?_⟩
  intro a ha b hb eq
  have q : A (T a) = A (T b) := by rw [atz,atz]; unfold F; rw [eq]
  change da.localInverse A (ContinuousLinearEquiv.refl ℝ (Config n 2)) x (A (T a)) = T a at ha
  rw [q] at ha
  have e : T a = T b := ha.symm.trans hb
  rw [← same G le_rfl a,e,same G le_rfl b]
end Rigidity.Plane

namespace Rigidity.Plane
variable {n : ℕ} {G D : Graph n} {p : ℝ} {x : Config n 2}

lemma mismatch_open (G : Graph n) (hp : 1 < p) :
    IsOpen {z : Config n 2 × Config n 2 | ¬ ∃ σ, Matches G p z.1 z.2 σ} := by
  suffices h : IsClosed {z : Config n 2 × Config n 2 | ∃ σ, Matches G p z.1 z.2 σ} from h.isOpen_compl
  simp only [Matches,setOf_exists,setOf_forall]
  apply isClosed_iUnion_of_finite
  intro σ
  refine isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_eq ?_ ?_
  all_goals
    apply Continuous.rpow_const _ (fun _ => Or.inr (by linarith))
    fun_prop

lemma open_projection {X : Type} [TopologicalSpace X] [BaireSpace X]
    [SecondCountableTopology X] [T2Space X] {U : Set X}
    (op : IsOpen U) (ne : U.Nonempty) {S : Set (X × X)} (cl : IsClosed S)
    {ι : Type} (K : ι → Set (X × X)) (compact : ∀ i, IsCompact (K i))
    (cov : ∀ᶠ x in residual _, x ∈ U → ∃ y, (x,y) ∈ S ∧ ∃ i, (x,y) ∈ interior (K i)) :
    ∃ i, (interior (Prod.fst '' (K i ∩ S))).Nonempty := by
  obtain ⟨T,ct,eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => interior (K i)) (fun _ => isOpen_interior)
  letI := ct.to_subtype
  let F := fun i : T => Prod.fst '' (K i.val ∩ S)
  by_contra! no
  have dense : (⋂ i : T, (F i)ᶜ) ∈ residual X := by
    apply countable_iInter_mem.mpr
    intro i
    apply residual_of_dense_open
    · exact (((compact i.val).inter_right cl).image continuous_fst).isClosed.isOpen_compl
    · rw [dense_iff_closure_eq,closure_compl]
      have e : interior (F i) = ∅ := no i.val
      rw [e,compl_empty]
  obtain ⟨x,hx,hf,hc⟩ := (dense_of_mem_residual (inter_mem dense cov)).inter_open_nonempty U op ne
  obtain ⟨y,hy,i,hi⟩ := hc hx
  have m : (x,y) ∈ ⋃ j, interior (K j) := mem_iUnion.mpr ⟨i,hi⟩
  rw [← eq] at m
  obtain ⟨j,hj⟩ := mem_iUnion.mp m
  obtain ⟨t,ht⟩ := mem_iUnion.mp hj
  exact mem_iInter.mp hf ⟨j,t⟩ ⟨(x,y),⟨interior_subset ht,hy⟩,rfl⟩
end Rigidity.Plane

namespace Rigidity.Plane
variable {n : ℕ} {G D : Graph n} {p : ℝ} {U : Set (Config n 2)}

theorem select_regular (le : D ≤ G) (hp : 1 < p) (op : IsOpen U) (ne : U.Nonempty)
    (bas : ∀ x ∈ U, BasisAt D G p x)
    (cov : ∀ᶠ x in residual _, x ∈ U → ∃ y, measurements G p x = measurements G p y ∧
      IndependentAt D p y ∧ ¬ ∃ σ, Matches G p x y σ) :
    ∃ (H : Config n 2 → Config n 2) (y : Config n 2), H y ∈ U ∧
      Branch G p H y ∧ ¬ ∃ σ, Matches G p (H y) y σ := by
  let X := Config n 2
  let S := {z : X × X | measurements G p z.1 = measurements G p z.2}
  let W := {z : X × X | ¬ ∃ σ, Matches G p z.1 z.2 σ}
  let Q := {y : X | IndependentAt D p y}
  have oq : IsOpen Q := isOpen_iff_mem_nhds.mpr fun _ h => independent_open hp h
  have c : Continuous (measurements G p (d := 2)) :=
    continuous_iff_continuousAt.mpr fun _ => (all_strict hp).continuousAt
  have cl : IsClosed S := isClosed_eq (c.comp continuous_fst) (c.comp continuous_snd)
  let I := {a : Set (X × X) × Set X // IsCompact a.1 ∧ IsOpen a.2 ∧ Sheet D G p a.2 ∧
    a.1 ⊆ (U ×ˢ (Q ∩ a.2)) ∩ W}
  let K := fun i : I => i.val.1
  have cover : ∀ᶠ x in residual _, x ∈ U → ∃ y, (x,y) ∈ S ∧ ∃ i, (x,y) ∈ interior (K i) := by
    filter_upwards [cov] with x hc hx
    obtain ⟨y,eq,iy,fail⟩ := hc hx
    obtain ⟨V,hv,sh⟩ := ((bas x hx).transfer le iy).sheet le hp
    have o : IsOpen ((U ×ˢ (Q ∩ interior V)) ∩ W) :=
      (op.prod (oq.inter isOpen_interior)).inter (mismatch_open G hp)
    obtain ⟨L,lc,li,ls⟩ := exists_compact_subset o
      (show (x,y) ∈ _ from ⟨⟨hx,iy,mem_interior_iff_mem_nhds.mpr hv⟩,fail⟩)
    have sh' : Sheet D G p (interior V) :=
      fun a ha b hb => sh a (interior_subset ha) b (interior_subset hb)
    exact ⟨y,eq,⟨(L,interior V),lc,isOpen_interior,sh',ls⟩,li⟩
  obtain ⟨i,x,hx⟩ := open_projection op ne cl K (fun i => i.property.1) cover
  obtain ⟨⟨a,y⟩,⟨hk,eq⟩,rfl⟩ := interior_subset hx
  obtain ⟨_,vo,sh,sub⟩ := i.property
  obtain ⟨⟨ha,iy,vy⟩,fail⟩ := sub hk
  have de : measurements D p a = measurements D p y :=
    funext fun e => congrFun eq ⟨e.val,e.property.1,le e.property.2⟩
  obtain ⟨H,hy,dh,reg⟩ := (bas a ha).lift le hp iy de
  refine ⟨H,y,hy.symm ▸ ha,⟨reg,?_⟩,hy.symm ▸ fail⟩
  obtain ⟨A,dA,_⟩ := reg.self_of_nhds
  have t : Tendsto H (𝓝 y) (𝓝 a) := hy ▸ dA.continuousAt.tendsto
  filter_upwards [dh,vo.mem_nhds vy,t.eventually (mem_interior_iff_mem_nhds.mp hx)]
    with z dz vz hz
  obtain ⟨⟨b,w⟩,⟨kw,ew⟩,be⟩ := hz
  change b = H z at be
  subst b
  have dw : measurements D p (H z) = measurements D p w :=
    funext fun e => congrFun ew ⟨e.val,e.property.1,le e.property.2⟩
  exact Eq.trans ew (sh w (sub kw).1.2.2 z vz (dw.symm.trans dz))
end Rigidity.Plane

namespace Rigidity.Plane
variable {n : ℕ} {G D : Graph n} {p : ℝ} {U : Set (Config n 2)}

theorem residual_regular (hp : 1 < p) (op : IsOpen U)
    (ind : ∀ x ∈ U, IndependentAt D p x)
    (small : interior (criticalValues D 2 p) = ∅) :
    ∀ᶠ x in residual (Config n 2), x ∈ U → ∀ y : Config n 2,
      measurements D p x = measurements D p y → IndependentAt D p y := by
  let F := measurements D p (d := 2)
  let K := fun m : ℕ => Metric.closedBall (0 : Config n 2) (m : ℝ) ∩
    {z | ¬ IndependentAt D p z}
  have cl : IsClosed {z : Config n 2 | ¬ IndependentAt D p z} := by
    have o : IsOpen {z : Config n 2 | IndependentAt D p z} :=
      isOpen_iff_mem_nhds.mpr fun _ h => independent_open hp h
    exact o.isClosed_compl
  have c : Continuous F := continuous_iff_continuousAt.mpr fun _ => (all_strict hp).continuousAt
  let V := fun m => U ∩ (F ⁻¹' (F '' K m))ᶜ
  have r (m : ℕ) : V m ∪ (closure U)ᶜ ∈ residual (Config n 2) := by
    apply residual_of_dense_open
    · have k := ((isCompact_closedBall (0 : Config n 2) (m : ℝ)).inter_right cl).image c
      exact (op.inter (k.isClosed.preimage c).isOpen_compl).union isClosed_closure.isOpen_compl
    have sub : U ⊆ closure (V m) := by
      intro x hx
      by_contra no
      have sur : Surjective (derivAll D p x) := by
        intro v
        obtain ⟨w,hw⟩ := fullRows_iff_surjective.mp (ind x hx) (fun e => v e / p)
        refine ⟨w,?_⟩
        funext e
        rw [deriv_apply,hw]
        exact mul_div_cancel₀ _ (by linarith)
      have hm := (all_strict (G := D) (x := x) hp).map_nhds_eq_of_surj
        (LinearMap.range_eq_top.mpr sur)
      have a : F x ∈ interior (criticalValues D 2 p) := by
        rw [mem_interior_iff_mem_nhds,show F = measurements D p (d := 2) from rfl,← hm]
        apply Filter.mem_of_superset (Filter.image_mem_map
          ((op.inter isClosed_closure.isOpen_compl).mem_nhds
            (show x ∈ U ∩ (closure (V m))ᶜ from ⟨hx,no⟩)))
        rintro _ ⟨z,⟨hz,nz⟩,rfl⟩
        have incl : F z ∈ F '' K m := by
          by_contra h
          exact nz (subset_closure (show z ∈ V m from ⟨hz,h⟩))
        obtain ⟨w,hw,ew⟩ := incl
        exact ⟨w,hw.2,ew⟩
      rw [small] at a
      exact a
    intro z
    by_cases hz : z ∈ closure U
    · exact closure_mono (subset_union_left (t := (closure U)ᶜ)) (closure_minimal sub isClosed_closure hz)
    · exact subset_closure (Or.inr hz)
  filter_upwards [countable_iInter_mem.mpr r] with x hx hu y eq
  by_contra fail
  obtain ⟨m,hm⟩ := exists_nat_gt (dist y 0)
  have a := (mem_iInter.mp hx m).resolve_right (not_not.mpr (subset_closure hu))
  exact a.2 ⟨y,⟨Metric.mem_closedBall.mpr hm.le,fail⟩,eq.symm⟩
end Rigidity.Plane

namespace Rigidity.Plane
variable {n : ℕ} {G D : Graph n} {p : ℝ}

theorem select_of_regular (le : D ≤ G) (hp : 1 < p)
    (base : ∃ x : Config n 2, BasisAt D G p x)
    (dense : Dense {z : Config n 2 | IndependentAt D p z})
    (small : interior (criticalValues D 2 p) = ∅) : SelectBranch G p := by
  intro U op ne bad
  obtain ⟨a,ba⟩ := base
  let V := U ∩ {z : Config n 2 | IndependentAt D p z}
  have vo : IsOpen V := op.inter (isOpen_iff_mem_nhds.mpr fun _ h => independent_open hp h)
  have reg := residual_regular (D := D) hp vo (fun _ h => h.2) small
  have cover : ∀ᶠ x in residual (Config n 2), x ∈ V → ∃ y,
      measurements G p x = measurements G p y ∧ IndependentAt D p y ∧
        ¬ ∃ σ, Matches G p x y σ := by
    filter_upwards [reg] with x hx hv
    obtain ⟨y,eq,fail⟩ := bad hv.1
    exact ⟨y,eq,hx hv y (funext fun e => congrFun eq
      ⟨e.val,e.property.1,le e.property.2⟩),fail⟩
  obtain ⟨H,y,hy,b,f⟩ := select_regular le hp vo (dense.inter_open_nonempty U op ne)
    (fun _ h => ba.transfer le h.2) cover
  exact ⟨H,y,hy.1,b,f⟩
end Rigidity.Plane

namespace Rigidity.Plane
open SimpleGraph
variable {n : ℕ} {G : Graph n} {p : ℝ}

theorem dense_universal (n : ℕ) (hp : 1 < p) (hne : p ≠ 2) :
    Dense {x : Config n 2 | Universal p x} := by
  by_cases h : ∃ z : ℤ, p = z
  · obtain ⟨m,rfl⟩ := Four.integer_form hp h
    have hm : 2 ≤ m := by
      by_contra! lt
      interval_cases m <;> norm_num at hp hne
    exact (Four.dense_algebraic n 2).mono fun _ hx _ hf =>
      (Four.good_independent (good hm) hx).mpr hf
  obtain ⟨U,_,dense,u⟩ := simultaneous_noninteger n 2 hp (fun z he => h ⟨z,he⟩)
  exact dense.mono fun x hx C => (u x hx C).2.1.mpr

theorem circuit_selection (hp : 1 < p) (hne : p ≠ 2) (hc : ForestCircuit G 2)
    (e : Edge G) (small : interior (criticalValues (G.deleteEdges {s(src e,dst e)}) 2 p) = ∅) :
    SelectBranch G p := by
  have dense := dense_universal n hp hne
  obtain ⟨x,hx⟩ := dense.nonempty
  exact select_of_regular (deleteEdges_le _) hp ⟨x,basis_delete hc e hx⟩
    (dense.mono fun z (h : Universal p z) => h _ (hc.delete e)) small
end Rigidity.Plane

namespace Rigidity.Plane
open SimpleGraph
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

theorem global_of_stress_and_selection (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (sel : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 → Edge C → SelectBranch C p)
    (stress : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 →
      Dense (interior {z : Config n 2 | GoodStress C p z})) : Global G p x := by
  apply global_of_empty_bad hp hx two red
  intro C sub hc
  have ex : Nonempty (Edge C) := by
    by_contra bad
    exact hc.1 (free_iff_forests.mp ⟨fun _ => 0,fullRows_iff_surjective.mpr
      (fun _ => ⟨0,funext fun e => (bad ⟨e⟩).elim⟩)⟩)
  obtain ⟨e⟩ := ex
  let D := C.deleteEdges {s(src e,dst e)}
  have le : D ≤ C := deleteEdges_le _
  apply empty_bad_of_selection hp e (sel C sub hc e)
  have dense := dense_universal n hp hne
  obtain ⟨a,ha⟩ := dense.nonempty
  have base : BasisAt D C p a := basis_delete hc e ha
  rw [dense_iff_inter_open]
  intro U op ne
  obtain ⟨z,hz,hs⟩ := (stress C sub hc).inter_open_nonempty U op ne
  obtain ⟨w,⟨hw,sw⟩,uw⟩ := dense.inter_open_nonempty _ (op.inter isOpen_interior) ⟨z,hz,hs⟩
  refine ⟨w,hw,mem_interior_iff_mem_nhds.mpr ?_⟩
  have iw : IndependentAt D p w := (basis_delete hc e uw).1
  filter_upwards [independent_open hp iw,mem_interior_iff_mem_nhds.mp sw] with b ib sb
  refine ⟨?_,sb⟩
  intro v hv
  apply (base.transfer le ib).2 v
  exact funext fun f => congrFun hv ⟨f.val,f.property.1,le f.property.2⟩

theorem global_of_stress_and_critical (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (small : ∀ D : Graph n, D ≤ G → Forests D 2 → interior (criticalValues D 2 p) = ∅)
    (stress : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 →
      Dense (interior {z : Config n 2 | GoodStress C p z})) : Global G p x := by
  apply global_of_stress_and_selection hp hne hx two red _ stress
  intro C sub hc e
  exact circuit_selection hp hne hc e (small _ ((deleteEdges_le _).trans sub) (hc.delete e))
end Rigidity.Plane
