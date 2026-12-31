module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadOpen
public import Rigidity.Euclidean3.FivePoints.FiveProofAnchor

@[expose] public section

/-! A single scalar condition on the marked labels. Both the omitted
label and the test vector can be chosen in S. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star
variable {M : Config n 4 →ₗ[ℝ] Mat4}

lemma pinned_test (k : Anchor S p a M)
    (m : Motion G p q) (pr : Pinned (S \ {a,b}) q) :
    first p b a M q = p b ⬝ᵥ q a := by
  have z : (M q)ᵀ *ᵥ p b = 0 := by
    apply orthogonal_four k.hp k.four.ge _
    intro i hi
    rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,← k.fit q _ hi]
    by_cases ib : i = b
    · subst i; exact m.1 _
    obtain ⟨ia,h⟩ := mem_erase.mp hi
    rw [pr i (mem_sdiff.mpr ⟨h,by simp [ia,ib]⟩),dotProduct_zero]
  change p b ⬝ᵥ (q a - M q *ᵥ p a) = _
  rw [dotProduct_sub,dotProduct_mulVec,← mulVec_transpose,z,zero_dotProduct,sub_zero]

lemma pin_first {Y : Finset (Fin n)} {B : Finset (Fin n)} (k : Anchor Y p a M)
    (sub : Y ⊆ B) (big : 4 ≤ B.card) (m : Motion G p q) (mr : Motion G p r)
    (same : ∀ i j, sigma p r i j = sigma p q i j) (b : Fin n) :
    first p b a M r = first p b a M q := by
  obtain ⟨K,_,f⟩ := trivial_of_fixed k.hp big (motion_sub m mr 1).1 (by
    intro i hi j hj _
    have e := same i j
    simp only [one_smul,sigma,Pi.sub_apply,dotProduct_sub] at e ⊢
    linarith)
  have u := k.zero b (show AffineOn Y p (r - (1:ℝ) • q) from ⟨K,fun _ h => f _ (sub h)⟩)
  rwa [one_smul,map_sub,sub_eq_zero] at u

structure Gate (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4)
    (v a b : Fin n) (M : Config n 4 →ₗ[ℝ] Mat4) : Prop extends Anchor S p a M where
  label : b ∈ S
  iff_aff : ∀ q, Motion (restrict G (V.erase v)) p q →
    (first p b a M q = 0 ↔ AffineOn (nbr G V v) p q)

namespace Star
variable (s : Star F G V S p v w L)
include s

lemma cut (k : Anchor S p a M) (hb : b ∈ S)
    (hits : ∀ q, Motion (restrict G (V.erase v)) p q → first p v w L q = 0 → first p b a M q = 0)
    (r) (mr : Motion (restrict G (V.erase v)) p r) (nz : first p b a M r ≠ 0) :
    Gate G V S p v a b M := by
  refine ⟨k,hb,fun q m => ?_⟩
  rw [← s.transfer_equiv m,s.transfer_ker m]
  refine ⟨fun z => ?_,hits q m⟩
  have nr : first p v w L r ≠ 0 := fun h => nz (hits r mr h)
  let t := first p v w L q / first p v w L r
  have h := hits _ (motion_sub mr m t)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nr,sub_self])
  rw [map_sub,map_smul,z,zero_sub,neg_eq_zero,smul_eq_mul] at h
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right nz)).resolve_right nr

lemma gate : ∃ a b M, Gate G V S p v a b M := by
  rcases s.bad with h|⟨a,ha,b,hb,ne,fix,⟨ρ,nz,rat⟩,q,m,pq,act⟩
  · obtain ⟨a,M,k⟩ := anchor_exists s.hp s.size
    obtain ⟨r,mr,bad⟩ := s.marked.deleted s.hv s.out (H := G) le_rfl (fun _ m => restrict_motion m _)
    have na : ¬ AffineOn S p r := mt (fun x => (s.transfer_ker mr).mpr ((s.affine_test h mr).mp x)) bad
    obtain ⟨b,hb,nz⟩ : ∃ b ∈ S, first p b a M r ≠ 0 := by
      by_contra! all
      apply na
      exact k.aff_iff.mpr (orthogonal_four s.hp (by rw [s.size]; decide : 4 ≤ S.card) _ all)
    exact ⟨a,b,M,s.cut k hb (fun _ u z => k.zero b ((s.affine_test h u).mpr z)) r mr nz⟩
  obtain ⟨M,f⟩ := interpolation s.hp (show (S.erase a).card = 4 by
    rw [card_erase_of_mem ha,s.size])
  let D := S \ {a,b}
  have k : Anchor S p a M := ⟨s.hp,s.size,ha,f⟩
  have ds : D ⊆ S := sdiff_subset
  have dc : D.card = 3 := triple s.size ha hb ne
  have g : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair (motions G (V.erase v) p) p i j :=
    fun i hi j hj d r mr => mr.2 i j ⟨s.oldS (ds hi),s.oldS (ds hj),
      s.saturated _ (ds hi) _ (ds hj) d (fix _ hi _ hj d)⟩
  obtain ⟨r,mr,nr⟩ : ∃ r, Motion (restrict G (V.erase v)) p r ∧ first p b a M r ≠ 0 := by
    by_contra! all
    apply s.minimal _ (card_erase_lt_of_mem s.hv) G S
    refine ⟨s.oldS,s.size,.inr ⟨a,ha,b,hb,ne,g,⟨ρ,nz,?_⟩,q,restrict_motion m _,pq,act⟩⟩
    intro r mr pr
    exact ratio_test s.hp (restrict_motion m _) pq act (rat _ m pq)
      (fun x mx px => (pinned_test k (b := b) mx px).symm.trans (all _ mx)) mr pr
  refine ⟨a,b,M,s.cut k hb ?_ r mr nr⟩
  intro t mt z
  obtain ⟨u,mu,pu,same⟩ := pin s.hp dc (a := a) (by simp [D]) g mt
  have big : 4 ≤ (V.erase v).card := le_trans (by rw [s.size]; decide : 4 ≤ S.card)
    (card_le_card s.oldS)
  have l : Anchor (nbr G V v) p w L := ⟨s.hp,s.degreeFive,s.hw,s.fit⟩
  have e := s.ratio ha hb ne (D := D) rfl m pq act nz rat u mu
    ((pin_first l nbr_subset big mt mu same v).trans z) pu
  rw [← pin_first k s.oldS big mt mu same b,pinned_test k (b := b) mu pu]
  exact (pinned_ab mu nz e).1

end Star
end Rigidity.E3.Bad
