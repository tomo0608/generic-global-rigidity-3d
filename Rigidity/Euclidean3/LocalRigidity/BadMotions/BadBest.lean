module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadRedirectPair

@[expose] public section

/-! JT Claim 6.5 and Lemma 6.6. In the extremal graph an external
degree-five vertex with a neighbour outside S has a deletion motion
trivial on S that changes every pair of its neighbourhood. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star

lemma rigid_count (hp : AlgebraicGeneric p) (big : 5 ≤ V.card)
    (tr : ∀ q, Motion (restrict G V) p q → TrivialOn V p q) : 3 * V.card ≤ rank G V + 6 := by
  have inc : FiveProof.motions G V p ≤ cliqueSpace V p := by
    intro q m
    exact (clique_iff hp (by omega : 4 ≤ V.card)).mpr ⟨(show Motion (restrict G V) p q from m).1,tr _ m⟩
  have le := Submodule.finrank_mono inc
  have eq := motion_excess hp big G
  omega

namespace Star
variable (s : Star F G V S p v w L)
include s

lemma redirected_minimal (fr : Frozen G V S p v) : Minimal (redirect G V S v) V S p := by
  let J := redirect G V S v
  have af := s.frozen_type fr
  have cnt : (edges J V).card + 7 = 3 * V.card :=
    redirect_count s.toMinimal s.hv ⟨s.out,s.degreeFive⟩
  have big := s.size.ge.trans (card_le_card s.sub)
  obtain ⟨i,hi,j,hj,ne,miss⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ G.Adj i j := by
    by_contra! all
    obtain ⟨q,m,nt⟩ := s.toCounter.nontrivial s.hp
    exact nt (trivial_of_fixed s.hp (by rw [s.size]; decide) m.1
      (fun i hi j hj ne => m.2 _ _ ⟨s.sub hi,s.sub hj,all i hi j hj ne⟩))
  have le := rank_bound (show edges J V ⊆ pairs V from filter_subset _ _)
  rw [euclideanRank_edges] at le
  have rg : rank J V = (edges J V).card := by
    have h : 3 * V.card ≤ rank (addPair J i j) V + 6 := by
      apply rigid_count s.hp big
      intro q m
      have u : Motion (restrict J V) p q :=
        ⟨m.1,fun a b e => m.2 _ _ ⟨e.1,e.2.1,.inl e.2.2⟩⟩
      have z := m.2 _ _ ⟨s.sub hi,s.sub hj,
        .inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl ⟨rfl,rfl⟩⟩)⟩
      exact s.lift_trivial fr af hi hj ne miss u (s.redirected_pair af hi hj ne miss u z)
    have t := step (euclidean_matroid V) (show edges J V ⊆ pairs V from filter_subset _ _)
      (pair_mem (s.sub hi) (s.sub hj) ne)
    rw [← edges_insert (s.sub hi) (s.sub hj) ne,euclideanRank_edges,euclideanRank_edges] at t
    omega
  obtain ⟨q,m,nt⟩ : ∃ q, Motion (restrict J V) p q ∧ ¬ TrivialOn S p q := by
    by_contra! all
    have c := rigid_count s.hp big (G := J)
      (fun q m => s.lift_trivial fr af hi hj ne miss m (all q m))
    omega
  have stay {a b} (ha : a ∈ S) (hb : b ∈ S) (g : G.Adj a b) : J.Adj a b :=
    .inl ⟨s.oldS ha,s.oldS hb,g⟩
  obtain ⟨a,ha,b,hb,d,z⟩ := af.2
  have g := stay ha hb (s.saturated _ ha _ hb d z)
  refine ⟨⟨s.sub,s.size,.inl ⟨⟨fun _ r => s.redirected_affine af r,q,m,nt⟩,a,ha,b,hb,d,
    fun _ u => u.2 _ _ ⟨s.sub ha,s.sub hb,g⟩⟩⟩,rg,cnt,?_,s.minimal⟩
  intro x hx y hy nd h
  apply stay hx hy
  by_contra no
  exact nt (s.redirected_pair af hx hy nd no m (h _ m))

lemma free (best : Best G V S p) (ext : ∃ j ∈ nbr G V v, j ∉ S) :
    ∃ q, Motion (restrict G (V.erase v)) p q ∧ TrivialOn S p q ∧ ¬ TrivialOn (nbr G V v) p q := by
  by_contra! all
  obtain ⟨j,hj,out⟩ := ext
  exact not_lt_of_ge (best.maximum _ (s.redirected_minimal all))
    (redirect_weight s.toMinimal s.hv ⟨s.out,s.degreeFive⟩ hj out)

lemma free_pair (best : Best G V S p) (ext : ∃ j ∈ nbr G V v, j ∉ S)
    (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v) (ne : i ≠ j) :
    ∃ r, Motion (restrict G (V.erase v)) p r ∧ TrivialOn S p r ∧ sigma p r i j ≠ 0 := by
  let H := G ⊔ SimpleGraph.fromRel (fun a b => a ∈ S ∧ b ∈ S)
  obtain ⟨q,m,tr,nt⟩ := s.free best ext
  have mq : Motion (restrict H (V.erase v)) p q := by
    obtain ⟨K,sk,f⟩ := tr
    refine ⟨m.1,fun a b e => ?_⟩
    rcases e.2.2 with g|g
    · exact m.2 _ _ ⟨e.1,e.2.1,g⟩
    have d : a ∈ S ∧ b ∈ S := ((SimpleGraph.fromRel_adj _ _ _).mp g).2.elim id And.symm
    rw [sigma,f _ d.1,f _ d.2]
    exact skew_pair sk _ _
  have restricts (r) (mr : Motion (restrict H (V.erase v)) p r) :
      Motion (restrict G (V.erase v)) p r ∧ TrivialOn S p r :=
    ⟨⟨mr.1,fun a b e => mr.2 _ _ ⟨e.1,e.2.1,.inl e.2.2⟩⟩,
      trivial_of_fixed s.hp (by rw [s.size]; decide) mr.1 (fun a ha b hb nd =>
        mr.2 _ _ ⟨s.oldS ha,s.oldS hb,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
          ⟨nd,.inl ⟨ha,hb⟩⟩)⟩)⟩
  by_contra! all
  apply s.minimal _ (card_erase_lt_of_mem s.hv) H (nbr G V v)
  refine ⟨nbr_subset,s.degreeFive,.inl ⟨⟨?_,q,mq,nt⟩,i,hi,j,hj,ne,fun r mr =>
    all r (restricts r mr).1 (restricts r mr).2⟩⟩
  intro r mr
  obtain ⟨u,K,sk,f⟩ := restricts r mr
  apply (s.transfer_equiv u).mp
  refine ⟨K,fun _ h => f _ (s.marked.sub h),fun _ => ⟨sk,?_⟩⟩
  rw [f _ s.marked.left]

lemma disjoint_stars (best : Best G V S p) (out : w ∉ S) :
    Disjoint (nbr G V v) (nbr G V w) := by
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨r,m,_,act⟩ := s.free_pair best ⟨w,s.hw,out⟩ s.hw hi (mem_filter.mp h).2.ne
  exact act (m.2 _ _ ⟨nbr_subset s.hw,nbr_subset hi,(mem_filter.mp h).2⟩)

end Star
end Rigidity.E3.Bad
