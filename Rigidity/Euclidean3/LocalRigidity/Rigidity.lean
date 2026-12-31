module

public import Rigidity.Euclidean3.LocalRigidity.Circuit
public import Rigidity.Converse

@[expose] public section

/-! Generic global rigidity implies ordinary local rigidity, independently
of the stress existence results. We first compute the rank of a clique. -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V X : Finset (Fin n)} {p u : Config n 3} {v : Fin n}

lemma clique_flex (xs : X ⊆ V) (mem : u ∈ flex V p (pairs X))
    {i j} (hi : i ∈ X) (hj : j ∈ X) : vel p u i j = 0 := by
  have h := (mem_flex (pairs_mono xs)).mp mem
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact h (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt⟩)
  · simp [vel]
  rw [vel_comm]
  exact h (j,i) (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,lt⟩)

lemma clique_growth (hp : AlgebraicGeneric p) (xs : X ⊆ V) (hv : v ∈ X)
    (size : 4 ≤ X.card) :
    euclideanRank V (pairs (X.erase v)) + 3 ≤ euclideanRank V (pairs X) := by
  let F := flex V p (pairs X)
  let H := flex V p (pairs (X.erase v))
  let f := LinearMap.single ℝ (fun _ : Fin n => Point 3) v
  let W := LinearMap.range f
  have dim : Module.finrank ℝ W = 3 := by
    rw [show W = _ from rfl,LinearMap.finrank_range_of_inj
      (show Function.Injective f from Pi.single_injective (M := fun _ : Fin n => Point 3) v)]
    simp [Point]
  have sub : F ⊔ W ≤ H := by
    refine sup_le (flex_anti (pairs_mono (erase_subset v X)) (pairs_mono xs)) ?_
    rintro _ ⟨x,rfl⟩
    apply (mem_flex (pairs_mono (Subset.trans (erase_subset v X) xs))).mpr
    rintro ⟨i,j⟩ mem
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp mem).1
    simp [vel,f,Pi.single_apply,(mem_erase.mp hi).1,(mem_erase.mp hj).1]
  have dis : Disjoint F W := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨x,rfl⟩
    obtain ⟨T,ts,tn⟩ := exists_subset_card_eq
      (show 3 ≤ (X.erase v).card by rw [card_erase_of_mem hv]; omega)
    let e := (equivFinOfCardEq tn).symm
    let a : Fin 3 → Fin n := fun i => (e i).val
    have good (i) : a i ≠ v ∧ a i ∈ X := mem_erase.mp (ts (e i).property)
    have z : x = 0 := by
      apply mulVec_injective_of_isUnit (frame_unit hp v a
        (fun _ _ eq => e.injective (Subtype.ext eq)) (fun i => (good i).1))
      rw [mulVec_zero]
      funext i
      have k := clique_flex xs h (good i).2 hv
      change (p (a i) - p v) ⬝ᵥ x = 0
      simp [vel,f,Pi.single_apply,(good i).1] at k
      rw [sub_dotProduct]; linarith
    rw [z,map_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq F W
  rw [dis.eq_bot,finrank_bot,dim] at h
  have le := Submodule.finrank_mono sub
  have a := rank_null hp V (pairs X)
  have b := rank_null hp V (pairs (X.erase v))
  unfold F H at *
  omega

theorem clique_rank (size : 5 ≤ V.card) (xs : X ⊆ V) (xn : 4 ≤ X.card) :
    euclideanRank V (pairs X) = 3 * X.card - 6 := by
  have m := euclidean_matroid V
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases eq : X.card = 4
    · rw [m.small size xs eq.le (Subset.refl _)]
      have h := pairs_twice X
      rw [eq] at h ⊢
      omega
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨p,hp⟩ := generic_exists n
    have up := m.clique_upper size xs xn
    have lo := clique_growth hp xs hv xn
    have sz := card_erase_of_mem hv
    rw [ih _ (erase_ssubset hv) (Subset.trans (erase_subset _ _) xs) (by omega),sz] at lo
    unfold capacity at up
    omega

theorem GGR.spans (hg : GGR G V) (hp : AlgebraicGeneric p) :
    Spans (restrict G V) (restrict (graphOf (pairs V)) V) 2 p := by
  intro u hu
  have two : (1:ℝ) < 2 := by norm_num
  obtain ⟨c,c0,dc,hc⟩ := regular_curve two (Four.strict_generic hp)
    (Eventually.of_forall fun y => at_generic hp y _) hu
  let H := restrict (graphOf (pairs V)) V
  have localEq : measurements H 2 ∘ c =ᶠ[𝓝 0] fun _ => measurements H 2 p := by
    filter_upwards [hc] with t ht
    funext e
    exact (hg p hp (c t) (equivalent_of_measurements ht) _ e.property.2.1 _ e.property.2.2.1).symm
  have der := (strictMeasurements (G := H) two (Four.strict_generic hp)).hasFDerivAt
  have d := (show HasFDerivAt (measurements H 2) (derivAll H 2 p) (c 0) by rw [c0]; exact der)
    |>.comp_hasDerivAt 0 dc
  have z := d.unique ((hasDerivAt_const 0 (measurements H 2 p)).congr_of_eventuallyEq localEq)
  intro e
  have a := congrFun z e
  rw [deriv_apply] at a
  exact (mul_eq_zero.mp a).resolve_left (by norm_num)

theorem GGR.rigid (hg : GGR G V) (size : 5 ≤ V.card) : Rigid G V := by
  obtain ⟨p,hp⟩ := generic_exists n
  have h := rank_mono_spans (hg.spans hp)
  have lo : euclideanRank V (pairs V) ≤ rank G V := by
    rw [euclideanRank,rank_at_generic hp,rank_at_generic hp]
    exact h
  have up := rank_inc (show edges G V ⊆ pairs V from filter_subset _ _) (Subset.refl _)
  rw [euclideanRank_edges] at up
  exact ⟨by omega,(le_antisymm up lo).trans (clique_rank size (Subset.refl V) (by omega))⟩

end Rigidity.E3
