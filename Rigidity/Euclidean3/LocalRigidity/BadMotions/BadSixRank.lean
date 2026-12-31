module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadSix

@[expose] public section

/-! The rank of the two extension equations and the bound on the
subspace with several vanishing beta vectors. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

lemma erase_count (G : Graph n) (hv : v ∈ V) :
    (edges G (V.erase v)).card + (nbr G V v).card = (edges G V).card := by
  rw [← star_complement,← star_card hv]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

lemma two_tests {A B : Submodule ℝ (Config n 4)} (f g : Config n 4 →ₗ[ℝ] ℝ)
    (h : ∀ q ∈ A, f q = 0 → g q = 0 → q ∈ B) :
    finrank ℝ A ≤ finrank ℝ B + 2 := by
  have k : A ⊓ LinearMap.ker (f.prod g) ≤ B := by
    intro q m
    have z : (f q,g q) = 0 := m.2
    exact h q m.1 (congrArg Prod.fst z) (congrArg Prod.snd z)
  have a := map_null A (f.prod g)
  have l := Submodule.finrank_mono k
  have e : finrank ℝ (A.map (f.prod g)) ≤ 2 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_prod])
  omega

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d

lemma big : 5 ≤ (J₁).card :=
  d.hx.size.ge.trans (card_le_card nbr_subset)

lemma sizeW : finrank ℝ C₁ + 4 ≤ finrank ℝ W₁ := by
  have h := motion_excess d.k.hp d.big G
  have t := erase_count G d.s.hv
  have e := erase_count G (nbr_subset d.s.hw)
  rw [d.s.degreeFive] at t
  rw [d.hx.size] at e
  have x := d.s.count
  have z : rank G J₁ ≤ (edges G J₁).card := by
    rw [← euclideanRank_edges]
    exact rank_bound (filter_subset _ _)
  have j : (J₁).card + 2 = V.card := by
    have l := card_erase_add_one (nbr_subset d.s.hw)
    have k := card_erase_add_one d.s.hv
    omega
  have cut := map_null (FiveProof.motions G J₁ p) (first p ℓ a M)
  have sm : finrank ℝ ((FiveProof.motions G J₁ p).map (first p ℓ a M)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  unfold W
  omega

lemma lift (m : q ∈ d.K) (h : second p u d.L q = 0) :
    ∃ r, Motion (restrict G V) p r ∧ ∀ i ∈ J₁, r i = q i := by
  let t := Function.update q v (d.L q *ᵥ p v)
  have f (i) (hi : i ∈ nbr G V u) : t i = d.L q *ᵥ p i := by
    by_cases e : i = v
    · subst i; simp [t]
    rw [show t i = q i from Function.update_of_ne e _ _]
    exact d.s.fit _ _ (mem_erase.mpr ⟨e,hi⟩)
  refine ⟨_,FiveProof.extend (d.extend m) (Subset.refl _) f h,?_⟩
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp (mem_erase.mp hi).2).1,
    Function.update_of_ne (mem_erase.mp hi).1]

lemma active (m : Motion (restrict G V) p q)
    (nt : ¬ TrivialOn S p q) (hi : i ∈ Y₁) (hj : j ∈ Y₁) (ne : i ≠ j) :
    mixed p i j d.L d.L q ≠ 0 := by
  have k := d.s.active_pair d.best ⟨v,d.s.hw,d.out⟩ m nt
    (mem_erase.mp hi).2 (mem_erase.mp hj).2 ne
  rw [sigma,d.s.fit q _ hi,d.s.fit q _ hj] at k
  exact k

lemma skew_of_test (m : q ∈ d.K) (h : second p u d.L q = 0)
    (hi : i ∈ Y₁) (hj : j ∈ Y₁) (ne : i ≠ j) (k : mixed p i j d.L d.L q = 0) :
    q ∈ C₁ := by
  obtain ⟨r,mr,f⟩ := d.lift m h
  have g : d.L r = d.L q := fits_eq d.k.hp d.s.four.ge (d.s.fit r)
    (fun i hi => (f i (old i hi)).trans (d.s.fit _ i hi))
  have a : TrivialOn S p r := by
    by_contra nt
    apply d.active mr nt hi hj ne
    change p i ⬝ᵥ d.L r *ᵥ p j + p j ⬝ᵥ d.L r *ᵥ p i = 0
    rw [g]; exact k
  obtain ⟨K,sk,fit⟩ := d.s.full_trivial d.k.hp mr a
  refine (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans d.big)).mpr ⟨vertex m.1,K,sk,?_⟩
  intro i hi
  rw [← f _ hi,fit _ (mem_erase.mp (mem_erase.mp hi).2).2]

lemma dimK : finrank ℝ d.K = finrank ℝ C₁ + 2 := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (Y₁).card by rw [d.s.four]; decide)
  have upper := two_tests (second p u d.L) (mixed p i j d.L d.L)
    (fun q m h => d.skew_of_test m h hi hj ne)
  have lower : finrank ℝ W₁ ≤ finrank ℝ d.K + 2 :=
    two_tests _ _ (fun q m h g => ⟨m,Prod.ext h g⟩)
  have x := d.sizeW
  omega

lemma dimW : finrank ℝ W₁ = finrank ℝ C₁ + 4 := by
  have lower : finrank ℝ W₁ ≤ finrank ℝ d.K + 2 :=
    two_tests (first p v d.b d.X) (second p v d.X) (fun q m h g => ⟨m,Prod.ext h g⟩)
  have x := d.sizeW
  have y := d.dimK
  omega

end Six
end Rigidity.E3.Bad
