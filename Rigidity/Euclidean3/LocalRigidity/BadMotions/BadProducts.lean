module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadGeneric

@[expose] public section

/-! Polarization at one regular direction removes the quadratic
remainder on all motions. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

lemma solve_two {a b c d x y : ℝ} (e : a * d ≠ b * c)
    (r : a * x + b * y = 0) (s : c * x + d * y = 0) : x = 0 ∧ y = 0 := by
  have nz : a * d - b * c ≠ 0 := sub_ne_zero.mpr e
  exact ⟨(mul_eq_zero.mp (show (a*d-b*c)*x = 0 by linear_combination d * r - b * s)).resolve_left nz,
    (mul_eq_zero.mp (show (a*d-b*c)*y = 0 by linear_combination a * s - c * r)).resolve_left nz⟩

lemma polar_cubic {U V : Mat4} (x y A B : Point 4)
    (e : ∀ z, (z ⬝ᵥ A) * quadratic U z + (z ⬝ᵥ B) * quadratic V z = 0)
    (u : quadratic U x = 0) (v : quadratic V x = 0) :
    (x ⬝ᵥ A) * (y ⬝ᵥ polar U x) + (x ⬝ᵥ B) * (y ⬝ᵥ polar V x) = 0 ∧
    ((y ⬝ᵥ polar U x) = 0 → (y ⬝ᵥ polar V x) = 0 →
       (x ⬝ᵥ A) * quadratic U y + (x ⬝ᵥ B) * quadratic V y = 0) := by
  have a := e (x+y)
  have b := e (x-y)
  have c := e y
  simp only [polar_eval,quadratic,add_dotProduct,sub_dotProduct,mulVec_add,mulVec_sub,
    dotProduct_add,dotProduct_sub] at a b c u v ⊢
  constructor
  · linear_combination (a-b)/2 - c - (y ⬝ᵥ A) * u - (y ⬝ᵥ B) * v
  intro h k
  linear_combination (a+b)/2 - (x ⬝ᵥ A) * u - (x ⬝ᵥ B) * v - (y ⬝ᵥ A) * h - (y ⬝ᵥ B) * k

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p


namespace Frame
variable {d : Six G V S p u v a ℓ M} {Z : Config n 4 →ₗ[ℝ] Mat4}
  {A B : Point 4} (f : Frame d w) (g : Quad d Z)
  (h : ∀ q ∈ W G ((V.erase u).erase v) p ℓ a M, polar (d.remForm w Z A B q) (p v) = 0)
local notation "T₁" => remForm d w Z A B

include f g h

lemma all_zero (m : q ∈ W₁) (y : Point 4) : quadratic (T₁ q) y = 0 := by
  obtain ⟨x,t,r,mt,mr,e⟩ := f.independent_eval
  have z := solve_two e (f.rem_annihilate g h mt x) (f.rem_annihilate g h mr x)
  have a := polar_cubic x y _ _ (f.rem_annihilate g h mt) z.1 z.2
  have b := polar_cubic x y _ _ (f.rem_annihilate g h mr) z.1 z.2
  have l := solve_two e a.1 b.1
  have s := solve_two e (a.2 l.1 l.2) (b.2 l.1 l.2)
  rw [f.rem_quad_eq g h m,s.1,s.2,mul_zero,mul_zero,add_zero]

omit h in
lemma product (m : q ∈ W₁) (x : Point 4) :
    quadratic (Z q) x =
      (x ⬝ᵥ f.coef Z f.y) * (x ⬝ᵥ d.alpha q) + (x ⬝ᵥ f.coef Z f.z) * (x ⬝ᵥ d.beta w q) := by
  have t := f.all_zero g (fun _ e => f.cancel g e) m x
  rw [rem_quad,dotProduct_comm (f.coef Z f.y) x,dotProduct_comm (f.coef Z f.z) x] at t
  linarith

end Frame

def Good (w : Fin n) (x : Point 4) := (W₁).map (d.F w x) = ⊤

namespace Frame
variable {d : Six G V S p u v a ℓ M} {Z : Config n 4 →ₗ[ℝ] Mat4}
  (f : Frame d w) (g : Quad d Z)

include f g

lemma high_zero (high : d.Good w (p i)) (t : ℝ)
    (van : ∀ q ∈ W₁, quadratic (Z q) (p i) = t * (p i ⬝ᵥ d.alpha q)) :
    p i ⬝ᵥ f.coef Z f.y = t ∧ p i ⬝ᵥ f.coef Z f.z = 0 := by
  unfold Good at high
  obtain ⟨q,m,h⟩ := (show ((1,0) : ℝ × ℝ) ∈ (W₁).map (d.F w (p i)) by rw [high]; trivial)
  obtain ⟨r,k,l⟩ := (show ((0,1) : ℝ × ℝ) ∈ (W₁).map (d.F w (p i)) by rw [high]; trivial)
  have a := f.product g m (p i)
  have b := f.product g k (p i)
  rw [van _ m,show p i ⬝ᵥ d.alpha q = 1 from congrArg Prod.fst h,
    show p i ⬝ᵥ d.beta w q = 0 from congrArg Prod.snd h,mul_one,mul_one,mul_zero,add_zero] at a
  rw [van _ k,show p i ⬝ᵥ d.alpha r = 0 from congrArg Prod.fst l,
    show p i ⬝ᵥ d.beta w r = 1 from congrArg Prod.snd l,mul_one,mul_zero,mul_zero,zero_add] at b
  exact ⟨a.symm,b.symm⟩

omit g in
lemma lowY : 3 ≤ ((Y₁).filter fun i => ¬ d.Good w (p i)).card := by
  have count := card_filter_add_card_filter_not (s := Y₁) (fun i => d.Good w (p i))
  rw [d.s.four] at count
  by_contra! small
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp
    (show 1 < ((Y₁).filter fun i => d.Good w (p i)).card by omega)
  obtain ⟨q,m,nt⟩ := d.s.toCounter.nontrivial d.s.hp
  have e (i) (hi : i ∈ (Y₁).filter fun i => d.Good w (p i)) :=
    f.high_zero (d.quadY) (mem_filter.mp hi).2 0 (by
      intro r mr
      rw [quadratic,← d.s.fit r i (mem_filter.mp hi).1,vertex mr i,zero_mul])
  have t := f.product (d.quadY) (d.W_of_motion m) (p i + p j)
  simp only [add_dotProduct,(e i hi).1,(e i hi).2,(e j hj).1,(e j hj).2,zero_add,zero_mul] at t
  have zi := m.1 i
  have zj := m.1 j
  rw [d.s.fit q i (mem_filter.mp hi).1] at zi
  rw [d.s.fit q j (mem_filter.mp hj).1] at zj
  apply d.active m nt (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
  change p i ⬝ᵥ d.L q *ᵥ p j + p j ⬝ᵥ d.L q *ᵥ p i = 0
  rw [quadratic,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add] at t
  linarith

omit g in
lemma lowB : 2 ≤ ((B₁).filter fun i => ¬ d.Good w (p i)).card := by
  have count := card_filter_add_card_filter_not (s := B₁) (fun i => d.Good w (p i))
  rw [d.hx.size] at count
  by_contra! small
  have e : f.coef d.X f.z = 0 := by
    apply orthogonal_four d.k.hp
      (show 4 ≤ ((B₁).filter fun i => d.Good w (p i)).card by omega)
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    by_cases eq : i = d.b
    · subst i
      apply (f.high_zero d.quadX h (-1) ?_).2
      intro q mq
      change p d.b ⬝ᵥ d.X q *ᵥ p d.b = -1 * (p d.b ⬝ᵥ (q d.b - d.X q *ᵥ p d.b))
      rw [dotProduct_sub,vertex mq d.b,zero_sub,neg_one_mul,neg_neg]
    apply (f.high_zero d.quadX h 0 ?_).2
    intro q mq
    rw [quadratic,← d.hx.fit q i (mem_erase.mpr ⟨eq,m⟩),vertex mq i,zero_mul]
  have k : f.z ∈ d.K := by
    refine ⟨f.mz,Prod.ext f.za ?_⟩
    change quadratic (d.X f.z) (p v) = 0
    rw [← f.coef_val d.quadX f.mz,e,dotProduct_zero]
  exact zero_ne_one ((d.beta_zero k f.hw).symm.trans f.zb)

end Frame
end Six
end Rigidity.E3.Bad
