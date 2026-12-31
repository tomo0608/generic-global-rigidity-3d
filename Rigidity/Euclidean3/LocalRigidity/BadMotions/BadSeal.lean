module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadSplit

@[expose] public section

/-! A motion on the double deletion fixing the marked set and the
four remaining neighbours is trivial. Otherwise its pinned restriction
gives a smaller counterexample of type B. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G H : Graph n} {S V T D : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j c : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}



def sealGraph (G : Graph n) (S D : Finset (Fin n)) :=
  (G ⊔ SimpleGraph.fromRel (fun a b => a ∈ S ∧ b ∈ S)) ⊔
    SimpleGraph.fromRel (fun a b => a ∈ D ∧ b ∈ D)

lemma seal_iff (hs : S ⊆ T) (hd : D ⊆ T) :
    Motion (restrict (sealGraph G S D) T) p q ↔
      Motion (restrict G T) p q ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → sigma p q i j = 0) ∧
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → sigma p q i j = 0) := by
  constructor
  · intro m
    exact ⟨⟨m.1,fun i j e => m.2 i j ⟨e.1,e.2.1,.inl (.inl e.2.2)⟩⟩,
      fun i hi j hj ne => m.2 i j ⟨hs hi,hs hj,.inl (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨ne,.inl ⟨hi,hj⟩⟩))⟩,
      fun i hi j hj ne => m.2 i j ⟨hd hi,hd hj,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨ne,.inl ⟨hi,hj⟩⟩)⟩⟩
  rintro ⟨m,s,t⟩
  refine ⟨m.1,fun i j e => ?_⟩
  rcases e.2.2 with (g|g)|g
  · exact m.2 i j ⟨e.1,e.2.1,g⟩
  · obtain ⟨k,h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp g
    have ij : i ∈ S ∧ j ∈ S := h.elim id And.symm
    exact s _ ij.1 _ ij.2 k
  obtain ⟨k,h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp g
  have ij : i ∈ D ∧ j ∈ D := h.elim id And.symm
  exact t _ ij.1 _ ij.2 k

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d

lemma pinned (dc : D.card = 3) (ds : D ⊆ Y₁)
    (m : q ∈ W₁) (tr : TrivialOn S p q) (py : Pinned Y₁ q) : TrivialOn J₁ p q := by
  let H := sealGraph G S Y₁
  have ys : Y₁ ⊆ J₁ := fun _ h => old _ h
  have fixed (i) (hi : i ∈ D) (j) (hj : j ∈ D) (ne : i ≠ j) :
      FixedPair (Bad.motions H J₁ p) p i j :=
    fun _ r => ((seal_iff d.subS ys).mp r).2.2 _ (ds hi) _ (ds hj) ne
  have mq : Motion (restrict H J₁) p q := (seal_iff d.subS ys).mpr
    ⟨m.1,fun _ hi _ hj _ => tr_rate tr hi hj,fun i hi j hj _ => by
      rw [sigma,py i hi,py j hj,dotProduct_zero,dotProduct_zero,add_zero]⟩
  obtain ⟨t,k,n⟩ := d.propbeta
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp n
  obtain ⟨hi,ni⟩ := mem_filter.mp hi
  obtain ⟨hj,nj⟩ := mem_filter.mp hj
  have outer {b} (hb : b ∈ B₁) : b ∉ D :=
    fun h => disjoint_left.mp d.disjoint (mem_erase.mp (ds h)).2 hb
  have form (x) (mx : Motion (restrict H J₁) p x) (px : Pinned D x) :
      d.L x = 0 ∧ ∀ b ∈ B₁, x b = t b • d.alpha x := by
    obtain ⟨r,s,f⟩ := (seal_iff d.subS ys).mp mx
    obtain ⟨A,sk,g⟩ := trivial_of_fixed d.k.hp d.s.four.ge r.1 f
    obtain ⟨K,_,fit⟩ := trivial_of_fixed d.k.hp (by rw [d.k.size]; decide : 4 ≤ S.card) r.1 s
    have zero : d.L x = 0 := fits_eq d.k.hp d.s.four.ge (d.s.fit x) (fun i hi => by
      rw [g _ hi,skew_pinned sk d.k.hp dc (fun j hj => (g _ (ds hj)).symm.trans (px _ hj)),
        zero_mulVec])
    refine ⟨zero,fun b hb => ?_⟩
    have z := k b hb x ⟨r,d.k.toAnchor.zero ℓ ⟨K,fit⟩⟩
    change x b + (d.L x)ᵀ *ᵥ p b = _ at z
    rwa [zero,transpose_zero,zero_mulVec,add_zero] at z
  have less : (J₁).card < V.card :=
    (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem d.s.hv)
  have pq : Pinned D q := fun _ h => py _ (ds h)
  have zero := d.s.pin_forbidden less dc (Subset.trans ds ys) (nbr_subset hi) (nbr_subset hj) ij
    (outer hi) (outer hj) (div_ne_zero nj ni) (H := H) fixed
    (fun x mx px => by
      have f := (form x mx px).2
      rw [f j hj,f i hi,smul_smul,div_mul_cancel₀ _ ni]) mq pq
  obtain ⟨l,f⟩ := form q mq pq
  rw [f i hi] at zero
  have a := (smul_eq_zero.mp zero).resolve_left ni
  have mq' := d.in_K m (by rw [a,dotProduct_zero]) (by
    change p v ⬝ᵥ d.L q *ᵥ p v = 0
    rw [l,zero_mulVec,dotProduct_zero])
  exact ((clique_iff d.k.hp ((by decide : 4 ≤ 5).trans d.big)).mp (d.alpha_kernel mq' a)).2

end Six
end Rigidity.E3.Bad
