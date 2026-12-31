module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadFrozen

@[expose] public section

/-! In the frozen case the original marked set is affine. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star

namespace Star
variable (s : Star F G V S p v w L)
include s

lemma frozen_type (fr : Frozen G V S p v) : BadA (motions G V p) S p := by
  rcases s.bad with h|⟨a,ha,b,hb,ne,fix,⟨ρ,nz,rat⟩,q,m,pq,act⟩
  · exact h
  let D := S \ {a,b}
  have dc : D.card = 3 := triple s.size ha hb ne
  have ds : D ⊆ S := sdiff_subset
  have f := fix_ab s.hp dc (a := a) (by simp [D]) fix nz rat
  have nt : ¬ TrivialOn S p q := by
    rintro ⟨K,sk,g⟩
    exact act ((g a ha).trans (skew_pinned sk s.hp dc
      (fun i hi => (g _ (ds hi)).symm.trans (pq _ hi)) _))
  suffices h : AffineOn S p q by
    obtain ⟨A,g⟩ := h
    refine ⟨⟨?_,q,m,nt⟩,a,ha,b,hb,ne,f⟩
    intro r mr
    obtain ⟨t,K,_,l⟩ := s.unimotion s.hp m nt mr
    refine ⟨K + t • A,fun i hi => ?_⟩
    have x := l i (s.sub hi)
    rw [Pi.sub_apply,Pi.smul_apply,g i hi] at x
    rw [add_mulVec,smul_mulVec,← x,sub_add_cancel]
  by_contra na
  let W := V.erase v
  have small := s.minimal _ (card_erase_lt_of_mem s.hv)
  have fixed (J : Graph n) (le : G ≤ J) (i) (hi : i ∈ D) (j) (hj : j ∈ D) (d : i ≠ j) :
      FixedPair (motions J W p) p i j := fun r mr =>
    mr.2 i j ⟨s.oldS (ds hi),s.oldS (ds hj),le (s.saturated _ (ds hi) _ (ds hj) d (fix _ hi _ hj d))⟩
  obtain ⟨y,my,py,bad⟩ : ∃ y, Motion (restrict G W) p y ∧ Pinned D y ∧ y b ≠ ρ • y a := by
    by_contra! all
    exact small G S ⟨s.oldS,s.size,.inr
      ⟨a,ha,b,hb,ne,fixed G le_rfl,⟨ρ,nz,all⟩,q,restrict_motion m _,pq,act⟩⟩
  have ab := my.2 _ _ ⟨s.oldS ha,s.oldS hb,s.saturated a ha b hb ne f⟩
  obtain ⟨c,hc,det⟩ := s.detect ha hb ne (D := D) rfl pq (rat _ m pq) na y my ab bad
  obtain ⟨r,mr,pr,nr,eq,zero⟩ := s.select fr ha hb ne (D := D) rfl m pq act nz rat c
  let J := addPair (addPair G c a) c b
  have sub : G ≤ J := le_trans le_sup_left le_sup_left
  have mj : Motion (restrict J W) p r := by
    have ca : sigma p r c a = 0 := by rw [sigma,zero,pr _ hc,dotProduct_zero,add_zero]
    have cb : sigma p r c b = 0 := by
      rw [sigma,eq,dotProduct_smul,zero,smul_zero,pr _ hc,dotProduct_zero,add_zero]
    have g := motion_addPair (motion_addPair mr ca) cb
    exact ⟨g.1,fun i j e => g.2 _ _ (e.2.2.imp
      (fun k => k.imp (fun l => ⟨e.1,e.2.1,l⟩) id) id)⟩
  apply small J S
  refine ⟨s.oldS,s.size,.inr ⟨a,ha,b,hb,ne,fixed J sub,⟨ρ,nz,?_⟩,r,mj,pr,nr⟩⟩
  intro t mt pt
  have ti : Motion (restrict J W) p t := mt
  have mg : Motion (restrict G W) p t :=
    ⟨ti.1,fun i j e => ti.2 _ _ ⟨e.1,e.2.1,sub e.2.2⟩⟩
  have da : c ≠ a := fun e => (mem_sdiff.mp hc).2 (by simp [e])
  have db : c ≠ b := fun e => (mem_sdiff.mp hc).2 (by simp [e])
  have ca := ti.2 _ _ ⟨s.oldS (ds hc),s.oldS ha,.inl (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨da,.inl ⟨rfl,rfl⟩⟩))⟩
  have cb := ti.2 _ _ ⟨s.oldS (ds hc),s.oldS hb,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨db,.inl ⟨rfl,rfl⟩⟩)⟩
  simp only [sigma,pt _ hc,dotProduct_zero,add_zero] at ca cb
  have rat' := s.ratio ha hb ne (D := D) rfl m pq act nz rat
  have yne : first p v w L y ≠ 0 := fun e => bad (rat' y my e py)
  let k := first p v w L t / first p v w L y
  have h := rat' _ (motion_sub my mg k)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ yne,sub_self])
    (fun i hi => by simp [pt i hi,py i hi])
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_sub,smul_comm ρ k] at h
  have z : t b - ρ • t a = k • (y b - ρ • y a) := by
    rw [smul_sub,sub_eq_iff_eq_add.mp h]
    abel
  have u : p c ⬝ᵥ (t b - ρ • t a) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,ca,cb,smul_zero,sub_zero]
  rw [z,dotProduct_smul,smul_eq_mul] at u
  exact sub_eq_zero.mp (by rw [z,(mul_eq_zero.mp u).resolve_right det,zero_smul])

end Star
end Rigidity.E3.Bad
