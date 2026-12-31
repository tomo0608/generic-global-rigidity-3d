module

public import Rigidity.Euclidean3.FivePoints.FiveProofSixRank

@[expose] public section

/-! Injectivity of the quadric on the two-dimensional quotient. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p u a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d

lemma skew_kernel (jt : Source.jt44) (m : q ∈ d.K) (sk : (d.L q)ᵀ = -d.L q) : q ∈ C₁ := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (Y₁).card by rw [d.s.four]; decide)
  exact d.skew_of_test jt m (skew_diag sk _) hi hj ne (skew_pair sk _ _)

lemma beta_vanish (_jt : Source.jt44) (m : q ∈ d.K) (_hw : w ∈ B₁) (z : d.beta w q = 0) :
    quadratic (d.L q) (p w) = 0 := by
  have e : q w = -((d.L q)ᵀ *ᵥ p w) := eq_neg_of_add_eq_zero_left z
  have t := vertex m.1 w
  rwa [e,polar_flip,neg_eq_zero] at t

lemma beta_kernel (jt : Source.jt44) (m : q ∈ d.K)
    (z : ∀ w ∈ B₁, d.beta w q = 0) : q ∈ C₁ := by
  apply d.skew_kernel jt m
  have sz : 10 ≤ (nbr G V u ∪ B₁).card := by
    rw [card_union_of_disjoint (d.disjoint jt),d.s.degreeFive,d.hx.size]
  obtain ⟨x,t,hx,nz,e⟩ := normalized_generic d.k.hp
  apply ten_skew hx nz sz
  rw [← e]
  intro i hi
  rcases mem_union.mp hi with h|h
  · by_cases iv : i = v
    · rw [iv]; exact d.quadratic_zero jt m
    rw [quadratic,← d.s.fit q i (mem_erase.mpr ⟨iv,h⟩)]
    exact vertex m.1 i
  exact d.beta_vanish jt m h (z i h)

lemma beta_pair (jt : Source.jt44) :
    2 ≤ ((B₁).filter fun w => ∃ q ∈ d.K, d.beta w q ≠ 0).card := by
  let T := (B₁).filter fun w => ∃ q ∈ d.K, d.beta w q ≠ 0
  obtain ⟨D,sub,z,k⟩ := finite_cut d.K (fun i => second p i d.L) T
  have le : D ≤ C₁ := by
    intro q m
    apply d.skew_kernel jt (sub m)
    have sz : 10 ≤ (nbr G V u ∪ B₁).card := by
      rw [card_union_of_disjoint (d.disjoint jt),d.s.degreeFive,d.hx.size]
    obtain ⟨x,t,hx,nz,e⟩ := normalized_generic d.k.hp
    apply ten_skew hx nz sz
    rw [← e]
    intro i hi
    rcases mem_union.mp hi with h|h
    · by_cases iv : i = v
      · rw [iv]; exact d.quadratic_zero jt (sub m)
      rw [quadratic,← d.s.fit q i (mem_erase.mpr ⟨iv,h⟩)]
      exact vertex (sub m).1 i
    by_cases y : d.beta i q = 0
    · exact d.beta_vanish jt (sub m) h y
    exact z q m i (mem_filter.mpr ⟨h,q,sub m,y⟩)
  have l := Submodule.finrank_mono le
  have r := d.dimK jt
  have b : (∑ j ∈ T, finrank ℝ (d.K.map (second p j d.L))) ≤ T.card :=
    le_trans (sum_le_sum (g := fun _ => 1) fun _ _ =>
      (Submodule.finrank_le _).trans (by simp)) (by simp)
  change 2 ≤ T.card
  omega

lemma trivial_Y (f : q ∈ C₁) :
    (d.L q)ᵀ = -d.L q := by
  obtain ⟨_,K,sk,g⟩ := (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans d.big)).mp f
  rwa [fits_eq d.k.hp d.s.four.ge (d.s.fit q) (show Fits _ p q K from
    fun i hi => g i (old i hi))]

lemma alpha_live (jt : Source.jt44) :
    ∃ q ∈ W₁, p v ⬝ᵥ d.alpha q ≠ 0 := by
  by_contra! z
  have sub : W₁ ⊓ LinearMap.ker (second p v d.X) ≤ d.K := by
    intro q m
    exact ⟨m.1,Prod.ext (z _ m.1) m.2⟩
  have bound := Submodule.finrank_mono sub
  have t := map_null W₁ (second p v d.X)
  have l : finrank ℝ ((W₁).map (second p v d.X)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  have e := d.dimK jt
  have f := d.dimW jt
  omega

end Six
end Rigidity.E3.FiveProof
