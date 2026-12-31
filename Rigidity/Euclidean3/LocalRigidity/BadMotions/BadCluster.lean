module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadOpen
public import Rigidity.Euclidean3.FivePoints.FiveProofSeven

@[expose] public section

/-! Five external stars around a common vertex. Every star contributes
a separate variation. Their interpolants cannot agree on a common
four-set, since that would give ten zeros of the same quadric. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {F : Form n} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {w : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}

structure Cluster (F : Form n) (G : Graph n) (V S U : Finset (Fin n)) (p : Config n 4)
    (w : Fin n) (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) : Prop where
  best : Best G V S p
  size : U.card = 5
  degree : (nbr G V w).card = 7
  out : w ∉ S
  stars : ∀ i ∈ U, Star F G V S p i w (L i)

theorem Best.cluster (hp : AlgebraicGeneric p) (c : Best G V S p)
    (hv : w ∈ V) (out : w ∉ S) (d : (nbr G V w).card = 7)
    (big : 5 ≤ ((nbr G V w).filter (Five G V S)).card) :
    ∃ F U L, Cluster F G V S U p w L := by
  obtain ⟨F,kf⟩ := c.mark hp
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq big
  have h : ∀ i, ∃ M, i ∈ U → Star F G V S p i w M := by
    intro i
    by_cases a : i ∈ U
    · obtain ⟨b,hi,deg⟩ := mem_filter.mp (sub a)
      obtain ⟨k,adj⟩ := mem_filter.mp b
      have m : w ∈ nbr G V i := mem_filter.mpr ⟨hv,adj.symm⟩
      obtain ⟨M,f⟩ := interpolation hp (show ((nbr G V i).erase w).card = 4 by
        rw [card_erase_of_mem m,deg])
      exact ⟨M,fun _ => ⟨c.toMinimal,kf,hp,k,hi,deg,m,f⟩⟩
    exact ⟨0,fun k => (a k).elim⟩
  choose M f using h
  exact ⟨F,U,M,c,sz,d,out,f⟩

namespace Cluster
variable (c : Cluster F G V S U p w L)
include c

lemma nonempty : U.Nonempty := card_pos.mp (by rw [c.size]; decide)

lemma sub : U ⊆ nbr G V w := by
  intro i hi
  have s := c.stars i hi
  exact mem_filter.mpr ⟨s.hv,s.adj.2.2.symm⟩

lemma noutside {i} (hi : i ∈ U) : Disjoint (nbr G V i) U := by
  have s := c.stars i hi
  exact Disjoint.mono_right c.sub (s.disjoint_stars c.best c.out)

lemma leaves {i} (hi : i ∈ U) :
    (nbr G V i).erase w ⊆ (V \ U).erase w := by
  intro j hj
  obtain ⟨ne,g⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨(mem_filter.mp g).1,
    disjoint_left.mp (c.noutside hi) g⟩⟩

lemma no_agreement {i} (hi : i ∈ U)
    (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (same : ∀ j ∈ U, L j q = L i q) : False := by
  have s := c.stars i hi
  have sz : 10 ≤ (nbr G V i ∪ U).card := by
    rw [card_union_of_disjoint (c.noutside hi),c.size,s.degreeFive]
  have sk : (L i q)ᵀ = -L i q := by
    obtain ⟨x,a,hx,nz,e⟩ := normalized_generic s.hp
    apply ten_skew hx nz sz
    rw [← e]
    intro j hj
    rcases mem_union.mp hj with k|k
    · rw [quadratic,← s.fitted m j k]
      exact m.1 _
    rw [← same j k]
    exact ((c.stars j k).zero_tests m).2
  exact s.four_active m nt ⟨L i q,sk,s.fit q⟩

lemma no_four {B : Finset (Fin n)}
    (size : 4 ≤ B.card) (all : ∀ i ∈ U, B ⊆ nbr G V i) : False := by
  obtain ⟨i,hi⟩ := c.nonempty
  have s := c.stars i hi
  obtain ⟨q,m,nt⟩ := s.toCounter.nontrivial s.hp
  refine c.no_agreement hi m nt (fun j hj => ?_)
  exact fits_eq s.hp size (fun k hk => (c.stars j hj).fitted m k (all j hj hk))
    (fun k hk => s.fitted m k (all i hi hk))

lemma leaves_large :
    5 ≤ (U.biUnion fun i => (nbr G V i).erase w).card := by
  by_contra! small
  let T := U.biUnion fun i => (nbr G V i).erase w
  have eq (i) (hi : i ∈ U) : (nbr G V i).erase w = T :=
    eq_of_subset_of_card_le (fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩)
      (by rw [(c.stars i hi).four]; exact Nat.le_of_lt_succ small)
  obtain ⟨i,hi⟩ := c.nonempty
  apply c.no_four (B := T)
  · rw [← eq i hi,(c.stars i hi).four]
  intro j hj
  rw [← eq j hj]
  exact erase_subset _ _

lemma at_least_twelve : 12 ≤ V.card := by
  obtain ⟨i,hi⟩ := c.nonempty
  have s := c.stars i hi
  have k := s.disjoint_stars c.best c.out
  have h := card_le_card (show nbr G V i ∪ nbr G V w ⊆ V from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rwa [card_union_of_disjoint k,s.degreeFive,c.degree] at h

end Cluster
end Rigidity.E3.Bad
