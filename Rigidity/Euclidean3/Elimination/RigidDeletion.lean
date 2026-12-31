module

public import Rigidity.Euclidean3.Geometry.Jets
public import Rigidity.Euclidean3.Elimination.Branches

@[expose] public section

/-! A rigid deletion fixes all distances on the neighbourhood, even if
the deletion itself is not globally rigid. Differentiate an affine row
while moving only the deleted vertex in the original realization. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3} {v : Fin n}

lemma jet_fixed {K : IntermediateField ℚ ℝ} {D : Differential K} {u : Config n 3}
    (a : ∀ i ∈ W, Jet3 D (p i) 0) (b : ∀ i, Jet3 D (q i) (u i))
    (he : Equivalent (restrict G W) 2 p q) : FixedAt G W q u := by
  intro i hi j hj e
  have k := (a i hi).distance (a j hj)
  rw [show sq (p i) (p j) = sq (q i) (q j) from he _ _ ⟨hi,hj,e⟩] at k
  have z := ((b i).distance (b j)).unique k
  simpa [vel] using z

theorem rigid_deletion (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (hv : v ∈ V) (size : 5 ≤ V.card) (rig : Rigid G (V.erase v))
    (big : 4 ≤ (nbr G V v).card) {i j} (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v) :
    sq (p i) (p j) = sq (q i) (q j) := by
  obtain ⟨z,hz⟩ := affine_delta hp he hv size rig hj
  have z0 : z = 0 := by
    funext k
    obtain ⟨K,D,u,dz,a,b,c⟩ := vertex_jet hp q v k z
    have av : Jet3 D (p v) (Pi.single k 1) := by simpa using a v
    have away (t) (m : t ∈ V.erase v) : Jet3 D (p t) 0 := by simpa [(mem_erase.mp m).1] using a t
    have eh : Equivalent (restrict G (V.erase v)) 2 p q := fun l r e =>
      he _ _ ⟨(mem_erase.mp e.1).2,(mem_erase.mp e.2.1).2,e.2.2⟩
    have f := jet_fixed away b eh
    have sz : 4 ≤ (V.erase v).card := by rw [card_erase_of_mem hv]; omega
    have row (t) (m : t ∈ nbr G V v) : p t ⬝ᵥ dz = p v ⬝ᵥ dz + z k := by
      have g := rig.fixed size (erase_subset _ _) sz hp eh f (nbr_subset m) (nbr_subset hj)
      have r := ((b t).distance (b j)).sub
        ((away t (nbr_subset m)).distance (away j (nbr_subset hj)))
      rw [hz t m] at r
      have h := r.unique (((away t (nbr_subset m)).sub av).dot c)
      unfold vel at g
      rw [g] at h
      simp [sub_dotProduct] at h
      linarith
    have zz := full_span hp big dz _ row
    have e := row i hi
    rw [zz] at e
    simpa using e.symm
  have m := hz i hi
  rw [z0,dotProduct_zero] at m
  exact (sub_eq_zero.mp m).symm

theorem no_witness (hv : v ∈ V) (size : 5 ≤ V.card) (rig : Rigid G (V.erase v))
    (big : 4 ≤ (nbr G V v).card) : ¬ Witness G V v p q := by
  rintro ⟨hp,he,e,m⟩
  obtain ⟨h,k⟩ := mem_filter.mp m
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp h).1
  exact k (rigid_deletion hp he hv size rig big a b)

lemma rank_cap (G : Graph n) (size : 5 ≤ V.card) (sub : W ⊆ V) (big : 4 ≤ W.card) :
    rank G W ≤ 3 * W.card - 6 := by
  have u := rank_inc (show edges G W ⊆ pairs W from filter_subset _ _) (pairs_mono sub)
  rwa [rank_inside sub,clique_rank size sub big] at u

theorem witness_one (s : Step G V v) (w : Witness G V v p q) : freedom G V v = 1 := by
  obtain ⟨hv,hc,_,lo⟩ := s
  have k := hc.1
  have sz : 4 ≤ (V.erase v).card := by rw [card_erase_of_mem hv]; omega
  have up := rank_cap G k (erase_subset _ _) sz
  by_contra bad
  unfold freedom at lo bad
  exact no_witness hv k ⟨by omega,by omega⟩ (hc.degree hv) w

theorem rigid_peel (hc : Conn G V 4) (hv : v ∈ V) (rig : Rigid G (V.erase v)) :
    GGR G V ↔ GGR (fill G {v}) (V.erase v) :=
  ⟨fun h => h.fill_vertex hv,fun h =>
    restore hc hv h (fun _ _ => no_witness hv hc.1 rig (hc.degree hv))⟩

theorem witness_missing (s : Step G V v) (w : Witness G V v p q) :
    missing G (V.erase v) (nbr G V v) ⊆ changedPairs (nbr G V v) p q := by
  have one := witness_one s w
  obtain ⟨hv,hc,_,_⟩ := s
  intro e m
  obtain ⟨mem,notclosed⟩ := mem_filter.mp m
  obtain ⟨ij,lt⟩ := mem_filter.mp mem
  obtain ⟨i,j⟩ := mem_product.mp ij
  refine mem_filter.mpr ⟨mem,fun eq => ?_⟩
  let H := addPair G e.1 e.2
  have sz : 4 ≤ (V.erase v).card := by rw [card_erase_of_mem hv]; have := hc.1; omega
  have up := rank_cap H hc.1 (erase_subset _ _) sz
  have inc : rank G (V.erase v) ≤ rank H (V.erase v) := by
    rw [rank_at_generic w.1,rank_at_generic w.1]
    exact rank_mono fun a b h => ⟨h.1,h.2.1,Or.inl h.2.2⟩
  have ne : rank H (V.erase v) ≠ rank G (V.erase v) :=
    fun a => notclosed ⟨lt.ne,nbr_subset i,nbr_subset j,a⟩
  unfold freedom at one
  have rig : Rigid H (V.erase v) := ⟨by omega,by omega⟩
  have ns : nbr G V v ⊆ nbr H V v := fun x h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
  refine no_witness hv hc.1 rig ((hc.degree hv).trans (card_le_card ns)) (p := p) (q := q)
    ⟨w.1,?_,?_⟩
  · rintro a b ⟨av,bv,adj|r⟩
    · exact w.2.1 _ _ ⟨av,bv,adj⟩
    rcases (SimpleGraph.fromRel_adj _ _ _).mp r with ⟨_,⟨ha,hb⟩|⟨ha,hb⟩⟩
    · rw [ha,hb]; exact eq
    rw [ha,hb]
    exact (sq_symm _ _).trans (eq.trans (sq_symm _ _))
  obtain ⟨x,mx⟩ := w.2.2
  exact ⟨x,mem_filter.mpr ⟨pairs_mono ns (mem_filter.mp mx).1,(mem_filter.mp mx).2⟩⟩


/-- Only the one-degree-of-freedom case remains after rigid_deletion.
The inclusion about missing pairs is a consequence, not an assumption. -/
def MovingBranches : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, OneStep G V v →
    ∀ p q, Witness G V v p q →
      (DifferencePlane (nbr G V v) p q ∧ ∃ L R I, Partition (nbr G V v) L R I ∧
        changedPairs (nbr G V v) p q = cross L R) ∨ Bv G V v

theorem distance_branches (m : MovingBranches) : DistanceBranches := by
  intro n G V v s p q w
  have a := witness_one s w
  refine ⟨a,(m G V v ⟨s,a⟩ p q w).imp_left ?_⟩
  rintro ⟨d,L,R,I,t,eq⟩
  exact ⟨d,L,R,I,⟨t,eq ▸ witness_missing s w⟩,eq⟩

end Rigidity.E3
