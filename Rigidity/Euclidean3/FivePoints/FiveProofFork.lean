module

public import Rigidity.Euclidean3.FivePoints.FiveProofPairStar

@[expose] public section

/-! The last type-B obstruction. A fixed triangle determines a normal
direction. If its pairing with the difference of the two selected
positions is nonzero, adding the edge between them gives type B. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

variable {D : Finset (Fin n)} {z : Fin n} {ρ : ℝ}

structure Fork (G : Graph n) (p : Config n 4) (D : Finset (Fin n))
    (a b z : Fin n) (ρ : ℝ) : Prop where
  jt : Source.jt44
  hp : AlgebraicGeneric p
  size : D.card = 3
  ad : a ∉ D
  bd : b ∉ D
  zd : z ∉ D
  az : a ≠ z
  bz : b ≠ z
  ne : a ≠ b
  nz : ρ ≠ 0
  free : ∀ i, ¬ G.Adj z i
  fix : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair {q | Motion G p q} p i j
  rat : ∀ q, Motion G p q → ∀ i ∈ D, sigma p q i b = ρ * sigma p q i a
  rich : ∀ i ∈ insert a D, ∃ q, Motion G p q ∧ sigma p q i b = 0 ∧
    ∃ j ∈ D, sigma p q j b ≠ 0

namespace Fork
variable (f : Fork G p D a b z ρ)
include f

lemma normal : ∃ x : Point 4, (∀ i ∈ D, p i ⬝ᵥ x = 0) ∧ p b ⬝ᵥ x = 1 ∧ p z ⬝ᵥ x ≠ 0 := by
  obtain ⟨L,h⟩ := interpolation f.hp (show (insert b D).card = 4 by
    rw [card_insert_of_notMem f.bd,f.size])
  let q : Config n 4 := fun i => if i = b then Pi.single 0 1 else 0
  let x := L q 0
  have t (i) (hi : i ∈ D) : p i ⬝ᵥ x = 0 := by
    rw [dotProduct_comm]
    change (L q *ᵥ p i) 0 = _
    rw [← h q i (mem_insert_of_mem hi)]
    simp [q,show i ≠ b from fun e => f.bd (e ▸ hi)]
  have e : p b ⬝ᵥ x = 1 := by
    rw [dotProduct_comm]
    change (L q *ᵥ p b) 0 = _
    rw [← h q b (mem_insert_self _ _)]
    simp [q]
  refine ⟨x,t,e,fun g => ?_⟩
  have u : x = 0 := orthogonal_four f.hp (show 4 ≤ (insert z D).card by
    rw [card_insert_of_notMem f.zd,f.size]) _ (fun i hi =>
      (mem_insert.mp hi).elim (fun k => k.symm ▸ g) (t i))
  rw [u,dotProduct_zero] at e
  exact zero_ne_one e

lemma ortho (m : Motion G p q) (pin : Pinned D q) (i) (hi : i ∈ D) :
    p i ⬝ᵥ (q b - ρ • q a) = 0 := by
  have h := f.rat _ m i hi
  rw [sigma,sigma,pin _ hi,dotProduct_zero,dotProduct_zero,add_zero,add_zero] at h
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,h,sub_self]

omit f in
lemma identity (a b : Fin n) (ρ : ℝ) (m : Motion G p q) :
    (p b - ρ • p a) ⬝ᵥ (q b - ρ • q a) = -ρ * sigma p q a b := by
  rw [sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,m.1 a,m.1 b,sigma]
  simp only [smul_eq_mul]; ring

lemma perpendicular (x : Point 4) (h : ∀ i ∈ D, p i ⬝ᵥ x = 0) (e : p b ⬝ᵥ x = 1)
    (y : Point 4) (k : ∀ i ∈ D, p i ⬝ᵥ y = 0) : y = (p b ⬝ᵥ y) • x := by
  apply sub_eq_zero.mp
  apply orthogonal_four f.hp (show 4 ≤ (insert b D).card by rw [card_insert_of_notMem f.bd,f.size])
  intro i hi
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rcases mem_insert.mp hi with g|g
  · rw [g,e,mul_one,sub_self]
  rw [h i g,k i g,mul_zero,sub_self]

lemma branch (x : Point 4) (h : ∀ i ∈ D, p i ⬝ᵥ x = 0) (e : p b ⬝ᵥ x = 1) :
    (p b - ρ • p a) ⬝ᵥ x = 0 := by
  by_contra nz
  let H := addPair G a b
  have old (q) (m : Motion H p q) : Motion G p q := ⟨m.1,fun _ _ h => m.2 _ _ (.inl h)⟩
  have fixed (i) (hi : i ∈ D) (j) (hj : j ∈ D) (ne : i ≠ j) :
      FixedPair {q | Motion H p q} p i j := fun q m => f.fix i hi j hj ne q (old q m)
  have rat (q) (m : Motion H p q) (pin : Pinned D q) : q b = ρ • q a := by
    have z := m.2 a b (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨f.ne,.inl ⟨rfl,rfl⟩⟩))
    have r := identity a b ρ (old q m)
    have t := f.perpendicular x h e _ (f.ortho (old q m) pin)
    rw [z,mul_zero,t,dotProduct_smul,smul_eq_mul] at r
    apply sub_eq_zero.mp
    rw [t,(mul_eq_zero.mp r).resolve_right nz,zero_smul]
  obtain ⟨q,m,u,i,hi,ne⟩ := f.rich a (mem_insert_self _ _)
  obtain ⟨r,mr,pr,same⟩ := Bad.pin f.hp f.size f.ad fixed (motion_addPair m u)
  have y := forbid f.jt f.hp f.size f.ad f.bd f.ne fixed f.nz rat mr pr
  exact ne (by rw [← same,sigma,pr i hi,rat _ mr pr,y,smul_zero,dotProduct_zero,
    dotProduct_zero,add_zero])

lemma edge_ab (m : Motion G p q) : sigma p q a b = 0 := by
  obtain ⟨x,h,e,_⟩ := f.normal
  obtain ⟨r,mr,pr,same⟩ := Bad.pin f.hp f.size f.ad f.fix m
  have k := identity a b ρ mr
  rw [f.perpendicular x h e _ (f.ortho mr pr),dotProduct_smul,f.branch x h e,smul_zero] at k
  rw [← same]
  exact (mul_eq_zero.mp k.symm).resolve_left (neg_ne_zero.mpr f.nz)

end Fork
end Rigidity.E3.FiveProof
