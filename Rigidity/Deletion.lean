module

public import Rigidity.Three

@[expose] public section

open SimpleGraph
open scoped Classical
noncomputable section
namespace Rigidity
attribute [local instance] compType
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

lemma plane_bound_no_packing (hn : 3 ≤ n) (h : ¬ Packs G 2) (p : ℝ) (y : Config n 2) :
    rowRank G p y ≤ 2*n-3 := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have b := component_bound G p y
  have pos : 0 < cc G := Fintype.card_pos_iff.mpr
    ⟨G.connectedComponentMk (Classical.arbitrary _)⟩
  have ne : rowRank G p y ≠ (n-1)*2 := fun eq => h (rigid_rank.mpr eq).packs
  omega

theorem deletion_basis (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (hg : Global G p x) (e : Edge G)
    (bad : ¬ Packs (G.deleteEdges {s(src e,dst e)}) 2) :
    ∃ A : Graph n, A ≤ G.deleteEdges {s(src e,dst e)} ∧ A.Connected ∧
      ec A = 2*n-3 ∧ IndependentAt A p x ∧
      ∀ y : Config n 2, IndependentAt A p y →
        Spans A (G.deleteEdges {s(src e,dst e)}) p y := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let H := G.deleteEdges {s(src e,dst e)}
  have sub : H ≤ G := deleteEdges_le _
  have r := rigid_rank.mp ((generic_local_iff_inf hp hne hx).mp hg.localRigidity)
  have count : ec H + 1 = ec G := delete_count e
  have ext := rank_extend (p := p) (x := x) sub
  have bound : rowRank H p x ≤ 2*n-3 := plane_bound_no_packing hn bad p x
  obtain ⟨A,le,sp,ind⟩ := basis_rows H p x
  have eq : rowRank A p x = 2*n-3 := by
    have a := rank_mono (p := p) (x := x) le
    have b := rank_mono_spans sp
    omega
  have size : ec A = 2*n-3 := (rank_independent ind).symm.trans eq
  refine ⟨A,le,?_,size,ind,?_⟩
  · have b := component_bound A p x
    have one : cc A ≤ 1 := by omega
    constructor
    intro i j
    exact ConnectedComponent.exact (Fintype.card_le_one_iff.mp one _ _)
  · intro y hi
    apply spans_of_rank le
    rw [rank_independent hi]
    exact (plane_bound_no_packing hn bad p y).trans size.ge

lemma edge_bound (hp : 1 < p) {d : ℕ} {a b : Point d} :
    ‖a-b‖ ≤ 1 + measureP p a b := by
  have nn (i : Fin d) : 0 ≤ |a i - b i| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have pos : 0 ≤ measureP p a b := Finset.sum_nonneg (fun i _ => nn i)
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1 + measureP p a b)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  rcases le_total |a i - b i| 1 with h|h
  · linarith
  have le : |a i - b i| ^ p ≤ measureP p a b :=
    Finset.single_le_sum (f := fun j => |a j - b j| ^ p) (fun j _ => nn j) (Finset.mem_univ i)
  have e := Real.rpow_le_rpow_of_exponent_le h hp.le
  rw [Real.rpow_one] at e
  linarith

theorem compact_pinned {d : ℕ} (hp : 1 < p) (hc : G.Connected)
    (x : Config n d) (o : Fin n) :
    IsCompact {y : Config n d | Equivalent G p x y ∧ y o = x o} := by
  let S := {y : Config n d | Equivalent G p x y ∧ y o = x o}
  have closed : IsClosed S := by
    change IsClosed ({y | Equivalent G p x y} ∩ {y : Config n d | y o = x o})
    refine IsClosed.inter ?_ (isClosed_eq (continuous_apply o) continuous_const)
    change IsClosed {y : Config n d | ∀ i j, G.Adj i j → measureP p (x i) (x j) = measureP p (y i) (y j)}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    apply isClosed_eq continuous_const
    unfold measureP
    apply continuous_finsetSum
    intro k _
    apply Continuous.rpow_const _ (fun _ => .inr (by linarith))
    fun_prop
  have path (i j : Fin n) (r : G.Reachable i j) :
      ∃ C : ℝ, ∀ y ∈ S, ‖y i - y j‖ ≤ C := by
    apply r.elim
    intro w
    clear r
    induction w with
    | nil => exact ⟨0,by simp⟩
    | @cons a b c edge _ ih =>
      obtain ⟨C,hC⟩ := ih
      refine ⟨1 + measureP p (x a) (x b) + C,?_⟩
      intro y hy
      rw [hy.1 a b edge]
      simp only [← dist_eq_norm] at hC ⊢
      apply (dist_triangle (y a) (y b) (y c)).trans
      rw [dist_eq_norm (y a)]
      exact add_le_add (edge_bound hp) (hC y hy)
  choose C hC using fun i => path i o (hc.preconnected i o)
  letI : Nonempty (Fin n) := ⟨o⟩
  obtain ⟨i,hi⟩ := Finite.exists_max C
  apply (isCompact_closedBall (0 : Config n d) (|C i| + ‖x o‖)).of_isClosed_subset closed
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |C i| + ‖x o‖)).mpr
  intro j
  have b := (hC j y hy).trans ((hi j).trans (le_abs_self _))
  rw [hy.2] at b
  have z := norm_add_le (y j - x o) (x o)
  rw [sub_add_cancel] at z
  exact z.trans (add_le_add b le_rfl)

open Filter Topology in
theorem deleted_edge_motion (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (hg : Global G p x) (e : Edge G)
    (bad : ¬ Packs (G.deleteEdges {s(src e,dst e)}) 2) (o : Fin n) :
    ∃ (c : ℝ → Config n 2) (w : ℝ), c 0 = x ∧ ContinuousAt c 0 ∧
      (∀ t, c t o = x o) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), Equivalent (G.deleteEdges {s(src e,dst e)}) p x (c t)) ∧
      HasDerivAt (fun t => measurements G p (c t) e) w 0 ∧ w ≠ 0 := by
  letI : Nonempty (Fin n) := ⟨o⟩
  let H := G.deleteEdges {s(src e,dst e)}
  obtain ⟨A,le,_,size,ind,_⟩ := deletion_basis hn hp hne hx hg e bad
  have r : MaxRank H p x := by
    intro y
    apply (plane_bound_no_packing hn bad p y).trans
    rw [← size,← independent_rank.mp ind]
    exact rank_mono le
  have ni : ¬ InfRigid H p x := fun h => bad h.packs
  unfold InfRigid at ni
  push_neg at ni
  obtain ⟨u,hu,a,b,ne⟩ := ni
  have nz : rate (weights G p x) u e ≠ 0 := by
    intro he
    apply ne
    apply ((generic_local_iff_inf hp hne hx).mp hg.localRigidity) u _ a b
    intro f
    by_cases h : f = e
    · rwa [h]
    · exact hu ⟨f.val,f.property.1,deleteEdges_adj.mpr ⟨f.property.2,
        fun h' => h (edge_inj h')⟩⟩
  obtain ⟨c,h0,dc,eq⟩ := regular_curve_all hp (Eventually.of_forall r) hu
  let z := fun t : ℝ => fun i => c t i + (x o - c t o)
  have same (t : ℝ) (i j : Fin n) :
      measureP p (z t i) (z t j) = measureP p (c t i) (c t j) := by simp [measureP,z]
  refine ⟨z,p * rate (weights G p x) u e,?_,?_,?_,?_,?_,mul_ne_zero (by linarith) nz⟩
  · funext i; simp [z,h0]
  · apply continuousAt_pi.mpr
    intro i
    exact ((continuous_apply i).continuousAt.comp dc.continuousAt).add
      (continuousAt_const.sub ((continuous_apply o).continuousAt.comp dc.continuousAt))
  · intro t; simp [z]
  · filter_upwards [eq] with t ht
    intro i j hij
    rw [same]
    exact equivalent_of_measurements ht i j hij
  · have hd := (all_strict (G := G) (x := c 0) hp).hasFDerivAt.comp_hasDerivAt 0 dc
    have de := (ContinuousLinearMap.proj e : (Edge G → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun t => measurements G p (c t) e) (derivAll G p (c 0) u e) 0 at de
    rw [h0,deriv_apply] at de
    exact de.congr_of_eventuallyEq (Eventually.of_forall fun t => same t _ _)
end Rigidity
