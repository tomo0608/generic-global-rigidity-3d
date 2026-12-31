module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadSixMove

@[expose] public section

/-! Closing argument of JT Lemma 7.9. A proportional family of three
edge rates produces a smaller pinned counterexample. We use linear
combinations of two motions to keep one prescribed rate active. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star
open Module
variable {W : Finset (Fin n)}

def ratePair (p : Config n 4) (a b : Fin n) : Config n 4 →ₗ[ℝ] ℝ where
  toFun q := sigma p q a b
  map_add' x y := by simp only [sigma,Pi.add_apply,dotProduct_add]; ring
  map_smul' t x := by simp [sigma,dotProduct_smul,mul_add]

lemma rate_sub (p q r : Config n 4) (i j : Fin n) (t : ℝ) :
    sigma p (q - t • r) i j = sigma p q i j - t * sigma p r i j := by
  simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

lemma Minimal.pin_forbidden (c : Minimal G V S p) (less : W.card < V.card)
    (dc : D.card = 3) (ds : D ⊆ W) (ha : a ∈ W) (hb : b ∈ W) (ne : a ≠ b)
    (ad : a ∉ D) (bd : b ∉ D) (nz : ρ ≠ 0)
    (fix : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair (motions H W p) p i j)
    (rat : ∀ r, Motion (restrict H W) p r → Pinned D r → r b = ρ • r a)
    (m : Motion (restrict H W) p q) (pq : Pinned D q) : q a = 0 := by
  by_contra act
  let X := insert a (insert b D)
  have eq : X \ {a,b} = D := by
    ext i
    by_cases ia : i = a
    · simp [ia,ad,X]
    by_cases ib : i = b
    · simp [ib,bd,X]
    simp [X,ia,ib]
  apply c.minimal W less H X
  refine ⟨insert_subset ha (insert_subset hb ds),by simp [X,ad,bd,ne,dc],
    .inr ⟨a,by simp [X],b,by simp [X],ne,?_⟩⟩
  dsimp only
  rw [eq]
  exact ⟨fix,⟨ρ,nz,rat⟩,q,m,pq,act⟩

structure Trap (H : Graph n) (W D : Finset (Fin n)) (p : Config n 4)
    (a b : Fin n) (ρ : ℝ) : Prop where
  hp : AlgebraicGeneric p
  dc : D.card = 3
  ds : D ⊆ W
  ha : a ∈ W
  hb : b ∈ W
  ne : a ≠ b
  ad : a ∉ D
  bd : b ∉ D
  nz : ρ ≠ 0
  fixed : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair (motions H W p) p i j
  rat : ∀ r, Motion (restrict H W) p r → ∀ i ∈ D, sigma p r i b = ρ * sigma p r i a
  kill : ∀ r, Motion (restrict H W) p r → (∀ i ∈ D, sigma p r i b = 0) → TrivialOn W p r
  dim : finrank ℝ (cliqueSpace W p) + 2 ≤ finrank ℝ (FiveProof.motions H W p)

namespace Trap
variable (s : Trap H W D p a b ρ)
include s

lemma large : 4 ≤ W.card :=
  le_trans (by rw [card_insert_of_notMem s.ad,s.dc] : 4 ≤ (insert a D).card)
    (card_le_card (insert_subset s.ha s.ds))

lemma witness (l : Config n 4 →ₗ[ℝ] ℝ) :
    ∃ q, Motion (restrict H W) p q ∧ l q = 0 ∧ ∃ i ∈ D, sigma p q i b ≠ 0 := by
  by_contra! h
  let A := FiveProof.motions H W p
  have sub : A ⊓ LinearMap.ker l ≤ cliqueSpace W p := by
    intro q m
    have mq : Motion (restrict H W) p q := m.1
    exact (clique_iff s.hp s.large).mpr ⟨mq.1,s.kill _ mq (h _ mq m.2)⟩
  have z := Submodule.finrank_mono sub
  have e := map_null A l
  have k : finrank ℝ (A.map l) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  have u := s.dim
  change _ ≤ finrank ℝ A at u
  omega

lemma choose_two :
    ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ ∀ l : Config n 4 →ₗ[ℝ] ℝ,
      ∃ q, Motion (restrict H W) p q ∧ l q = 0 ∧
        (sigma p q i b ≠ 0 ∨ sigma p q j b ≠ 0) := by
  obtain ⟨q,mq,_,i,hi,ai⟩ := s.witness 0
  obtain ⟨r,mr,z,j,hj,aj⟩ := s.witness (ratePair p i b)
  change sigma p r i b = 0 at z
  have ij : i ≠ j := fun e => aj (e ▸ z)
  refine ⟨i,hi,j,hj,ij,fun l => ?_⟩
  by_cases x : l q = 0
  · exact ⟨q,mq,x,.inl ai⟩
  by_cases y : l r = 0
  · exact ⟨r,mr,y,.inr aj⟩
  let t := l r / l q
  refine ⟨_,motion_sub mq mr t,by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ x,sub_self],
    .inl ?_⟩
  rw [rate_sub,z,zero_sub,neg_ne_zero]
  exact mul_ne_zero (div_ne_zero y x) ai

lemma diff_vanish (m : Motion (restrict H W) p q) (pq : Pinned D q) (hi : i ∈ D) :
    p i ⬝ᵥ (q b - ρ • q a) = 0 := by
  have k := s.rat _ m _ hi
  simp only [sigma,pq _ hi,dotProduct_zero,add_zero] at k
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,k,sub_self]

omit s in
lemma diff_cross (m : Motion (restrict H W) p q) :
    p b ⬝ᵥ (q b - ρ • q a) - ρ * (p a ⬝ᵥ (q b - ρ • q a)) = -ρ * sigma p q a b := by
  simp only [sigma,dotProduct_sub,dotProduct_smul,smul_eq_mul,m.1 a,m.1 b]
  ring

lemma exceptional (c : Minimal G V S p) (less : W.card < V.card) :
    ∃ z : Point 4, z ≠ 0 ∧ (∀ i ∈ D, p i ⬝ᵥ z = 0) ∧ p b ⬝ᵥ z = ρ * (p a ⬝ᵥ z) := by
  obtain ⟨r,mr,k,i,hi,act⟩ := s.witness (ratePair p a b)
  obtain ⟨q,m,pq,same⟩ := pin s.hp s.dc s.ad s.fixed mr
  have z : sigma p q a b = 0 := (same a b).trans k
  let J := addPair H a b
  have f : Motion (restrict J W) p q := by
    have h := motion_addPair m z
    exact ⟨h.1,fun i j e => h.2 _ _ (e.2.2.imp (fun h => ⟨e.1,e.2.1,h⟩) id)⟩
  have inc (t) (mt : Motion (restrict J W) p t) : Motion (restrict H W) p t :=
    ⟨mt.1,fun i j e => mt.2 _ _ ⟨e.1,e.2.1,.inl e.2.2⟩⟩
  by_contra! no
  have rat (t) (mt : Motion (restrict J W) p t) (pt : Pinned D t) : t b = ρ • t a := by
    have e := mt.2 a b ⟨s.ha,s.hb,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨s.ne,.inl ⟨rfl,rfl⟩⟩)⟩
    apply sub_eq_zero.mp
    by_contra ne
    apply no _ ne (fun i h => s.diff_vanish (inc t mt) pt h)
    have u := diff_cross (a := a) (b := b) (ρ := ρ) (inc t mt)
    rw [e,mul_zero] at u
    exact sub_eq_zero.mp u
  have za := c.pin_forbidden less s.dc s.ds s.ha s.hb s.ne s.ad s.bd s.nz
    (fun i hi j hj d r mr => s.fixed _ hi _ hj d _ (inc r mr)) rat f pq
  apply act
  rw [← same,sigma,pq i hi,rat q f pq,za,smul_zero,dotProduct_zero,dotProduct_zero,add_zero]

end Trap
end Rigidity.E3.Bad
