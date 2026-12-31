module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadSeal

@[expose] public section

/-! After three deletions, adding the two cliques leaves at least two
independent motions modulo rotations. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G H : Graph n} {S V T D : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j c : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d
variable (e : Six G V S p u w a ℓ M)
local notation "J₂" => Finset.erase (V.erase u) w
local notation "B₂" => nbr G (V.erase u) w
local notation "Y₂" => Finset.erase (nbr G V u) w
local notation "W₂" => W G J₂ p ℓ a M
local notation "D₀" => nbr G V u \ insert v (singleton w)
local notation "T₀" => Finset.erase J₁ w
local notation "W₀" => W G T₀ p ℓ a M
include e
local notation "H₀" => sealGraph G S D₀

omit d e in
lemma triple_sub : D₀ ⊆ T₀ := by
  intro i hi
  obtain ⟨h,n⟩ := mem_sdiff.mp hi
  simp only [mem_insert,mem_singleton,not_or] at n
  exact mem_erase.mpr ⟨n.2,mem_erase.mpr ⟨n.1,nbr_subset h⟩⟩

lemma three_less (ne : v ≠ w) : (T₀).card + 3 = V.card := by
  have x := card_erase_add_one d.s.hv
  have y := card_erase_add_one (nbr_subset d.s.hw)
  have z := card_erase_add_one (mem_erase.mpr ⟨ne.symm,nbr_subset e.s.hw⟩)
  omega

lemma lower (ne : v ≠ w) : finrank ℝ (cliqueSpace T₀ p) + 6 ≤ finrank ℝ W₀ := by
  have h := motion_excess d.k.hp (d.k.size.ge.trans (card_le_card (d.common e))) G
  have t := erase_count G d.s.hv
  have f := erase_count G (nbr_subset d.s.hw)
  have g := erase_count G (mem_erase.mpr ⟨ne.symm,nbr_subset e.s.hw⟩)
  rw [d.s.degreeFive] at t
  rw [d.hx.size] at f
  rw [e.layer d,e.hx.size] at g
  have x := d.s.count
  have z : rank G T₀ ≤ (edges G T₀).card := by
    rw [← euclideanRank_edges]
    exact rank_bound (filter_subset _ _)
  have j := d.three_less e ne
  have cut := map_null (FiveProof.motions G T₀ p) (first p ℓ a M)
  have sm : finrank ℝ ((FiveProof.motions G T₀ p).map (first p ℓ a M)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  unfold W
  omega

lemma freedom (ne : v ≠ w) :
    finrank ℝ (cliqueSpace T₀ p) + 2 ≤ finrank ℝ (FiveProof.motions H₀ T₀ p) := by
  obtain ⟨r,m,nt⟩ := d.s.toCounter.nontrivial d.k.hp
  obtain ⟨i,hi,j,hj,_,act⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ sigma p r i j ≠ 0 := by
    by_contra! h
    exact nt (trivial_of_fixed d.k.hp (by rw [d.k.size]; decide) m.1 h)
  let A := W₀ ⊓ LinearMap.ker (ratePair p i j)
  have s := map_null W₀ (ratePair p i j)
  have l : finrank ℝ ((W₀).map (ratePair p i j)) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  let f := fun b : Fin n × Fin n => ratePair p b.1 b.2
  obtain ⟨B,le,z,h⟩ := finite_cut A f (pairs D₀)
  have sub : B ≤ FiveProof.motions H₀ T₀ p := by
    intro q mq
    have a := le mq
    have k := d.one_cut e a.1 m hi hj act a.2
    refine (seal_iff (d.common e) (triple_sub (w := w) (v := v))).mpr
      ⟨a.1.1,fun _ hx _ hy _ => tr_rate k hx hy,fun x hx y hy neq => ?_⟩
    rcases lt_or_gt_of_ne neq with g|g
    · exact z _ mq (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,g⟩)
    rw [sigma,add_comm]
    exact z _ mq (y,x) (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,g⟩)
  have b : (∑ j ∈ pairs D₀, finrank ℝ (A.map (f j))) ≤ (pairs D₀).card :=
    le_trans (sum_le_sum (g := fun _ => 1) fun _ _ =>
      (Submodule.finrank_le _).trans (by simp)) (by simp)
  have a := Submodule.finrank_mono sub
  have g := d.lower e ne
  have k := pairs_twice D₀
  have dc : (D₀).card = 3 := triple d.s.degreeFive d.s.hw e.s.hw ne
  rw [dc] at k
  change _ + finrank ℝ A = _ at s
  omega

lemma pass_seal (m : Motion (restrict H₀ T₀) p q) :
    q ∈ W₀ ∧ TrivialOn S p q := by
  obtain ⟨r,f,_⟩ := (seal_iff (d.common e) (triple_sub (w := w) (v := v))).mp m
  have tr := trivial_of_fixed d.k.hp (by rw [d.k.size]; decide : 4 ≤ S.card) m.1 f
  refine ⟨⟨r,?_⟩,tr⟩
  obtain ⟨K,_,g⟩ := tr
  exact d.k.toAnchor.zero ℓ ⟨K,g⟩

lemma fixed_D (i) (hi : i ∈ D₀) (j) (hj : j ∈ D₀) (ne : i ≠ j) :
    FixedPair (Bad.motions H₀ T₀ p) p i j :=
  fun _ m => ((seal_iff (d.common e) (triple_sub (w := w) (v := v))).mp m).2.2 i hi j hj ne

end Six
end Rigidity.E3.Bad
