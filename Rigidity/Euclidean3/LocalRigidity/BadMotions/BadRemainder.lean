module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadFrame

@[expose] public section

/-! First and second variations of the remainder. The common
coefficients of the two products are varied at the same time as the
test motions. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

lemma polar_sub_outer (N : Mat4) (x y z : Point 4) :
    polar (N - vecMulVec x y) z = polar N z - ((z ⬝ᵥ y) • x + (z ⬝ᵥ x) • y) := by
  have t : (vecMulVec x y)ᵀ = vecMulVec y x := by ext; simp [vecMulVec_apply,mul_comm]
  simp only [polar,transpose_sub,t,add_mulVec,sub_mulVec,Five.outer_apply,
    dotProduct_comm x z,dotProduct_comm y z]
  abel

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

lemma rem_change {R : Rule} {x C D : Point 4} (m : q ∈ W₁)
    (dv : R.vec (p v) x) (c : R.vec A C) (e : R.vec B D) (t : d.Change R q r) :
    R.mat (T₁ q) (T₁ r - vecMulVec (d.alpha q) C - vecMulVec (d.beta w q) D) ∧
    polar (T₁ q) x = ((p v ⬝ᵥ C) • d.alpha q + (p v ⬝ᵥ d.alpha q) • C) +
      ((p v ⬝ᵥ D) • d.beta w q + (p v ⬝ᵥ d.beta w q) • D) := by
  have dt : R.mat (T₁ q) (T₁ r - vecMulVec (d.alpha q) C - vecMulVec (d.beta w q) D) := by
    intro i j
    have l := R.sub (R.sub (g.move t i j) (R.mul (t.da i) (c j)))
      (R.mul (t.db w f.hw i) (e j))
    simp only [remForm,Matrix.sub_apply,vecMulVec_apply]
    convert l using 1
    ring
  refine ⟨dt,?_⟩
  let N := T₁ r - vecMulVec (d.alpha q) C - vecMulVec (d.beta w q) D
  have dp : R.mat (T₁ q + (T₁ q)ᵀ) (N + Nᵀ) := fun i j => R.add (dt i j) (dt j i)
  have s : polar (T₁ q) x + polar N (p v) = 0 :=
    Rule.vecEq (Rule.mv dp dv) (show R.vec 0 0 from fun _ => R.zero) (h q m)
  unfold N at s
  rw [polar_sub_outer,polar_sub_outer,h r t.mem] at s
  linear_combination (norm := abel) s

lemma rem_move (m : q ∈ W₁) (x : Point 4) :
    ∃ (R : Rule) (r : Config n 4) (dx : Point 4), d.Change R q r ∧ R.vec (p v) x ∧ R.vec x dx ∧
      R.mat (T₁ q) (T₁ r - vecMulVec (d.alpha q) (polar (T₁ f.y) x) -
        vecMulVec (d.beta w q) (polar (T₁ f.z) x)) ∧
      polar (T₁ q) x = (p v ⬝ᵥ d.alpha q) • polar (T₁ f.y) x +
        (p v ⬝ᵥ d.beta w q) • polar (T₁ f.z) x := by
  let Q (i : Fin 3) := if i = 0 then q else if i = 1 then f.y else f.z
  have mem (i) : Q i ∈ W₁ := by
    unfold Q
    split
    · exact m
    split
    · exact f.my
    exact f.mz
  let extra (i : Fin 3 × Fin 4) := if i.1 = 0 then A i.2 else if i.1 = 1 then B i.2 else x i.2
  obtain ⟨R,t,dv,_,ex,k⟩ := d.move Q mem x extra
  let C (j) := t (0,j)
  let D (j) := t (1,j)
  have c : R.vec A C := fun i => ex (0,i)
  have e : R.vec B D := fun i => ex (1,i)
  obtain ⟨r,s⟩ := k 0
  obtain ⟨y,sy⟩ := k 1
  obtain ⟨z,sz⟩ := k 2
  have u := (f.rem_change g h f.my dv c e sy).2
  have l := (f.rem_change g h f.mz dv c e sz).2
  rw [f.ya,f.yb,one_smul,zero_smul,add_zero] at u
  rw [f.za,f.zb,zero_smul,one_smul,add_zero] at l
  have a : p v ⬝ᵥ C = 0 := by
    have z := polar_sym (T₁ f.y) (p v) x
    rw [h _ f.my,dotProduct_zero,u,dotProduct_add,dotProduct_add,dotProduct_smul,
      dotProduct_smul,f.ya,f.yb,smul_eq_mul,smul_eq_mul] at z
    linarith
  have b : p v ⬝ᵥ D = 0 := by
    have z := polar_sym (T₁ f.z) (p v) x
    rw [h _ f.mz,dotProduct_zero,l,dotProduct_add,dotProduct_add,dotProduct_smul,
      dotProduct_smul,f.za,f.zb,smul_eq_mul,smul_eq_mul] at z
    linarith
  simp only [a,b,zero_smul,zero_add,add_zero] at u l
  obtain ⟨dt,pq⟩ := f.rem_change g h m dv c e s
  refine ⟨R,r,fun i => t (2,i),s,dv,fun i => ex (2,i),?_,?_⟩
  · rw [u,l]; exact dt
  rw [a,b,zero_smul,zero_smul,zero_add,zero_add] at pq
  rw [u,l]; exact pq

lemma rem_zero (m : q ∈ d.K) (x : Point 4) : polar (T₁ q) x = 0 := by
  obtain ⟨_,_,_,_,_,_,_,y⟩ := f.rem_move g h m.1 x
  rwa [d.alpha_zero m,d.beta_zero m f.hw,zero_smul,zero_smul,add_zero] at y

lemma rem_quad_eq (m : q ∈ W₁) (x : Point 4) :
    quadratic (T₁ q) x = (p v ⬝ᵥ d.alpha q) * quadratic (T₁ f.y) x +
      (p v ⬝ᵥ d.beta w q) * quadratic (T₁ f.z) x := by
  obtain ⟨_,_,_,_,_,_,_,y⟩ := f.rem_move g h m x
  have s := polar_eval (T₁ q) x x
  rw [y,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    polar_eval,polar_eval] at s
  unfold quadratic
  linarith

lemma rem_annihilate (m : q ∈ d.K) (x : Point 4) :
    (x ⬝ᵥ d.alpha q) * quadratic (T₁ f.y) x +
      (x ⬝ᵥ d.beta w q) * quadratic (T₁ f.z) x = 0 := by
  obtain ⟨R,r,dx,c,dv,t,dt,_⟩ := f.rem_move g h m.1 x
  have z := f.rem_quad_eq g h m.1 x
  rw [d.alpha_zero m,d.beta_zero m f.hw,zero_mul,zero_mul,add_zero] at z
  have e := diff_quad dt t z
  rw [f.rem_zero g h m x,dotProduct_zero,add_zero,quadratic,sub_mulVec,sub_mulVec,
    Five.outer_apply,Five.outer_apply,dotProduct_sub,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm (polar (T₁ f.y) x) x,
    dotProduct_comm (polar (T₁ f.z) x) x,polar_eval,polar_eval] at e
  have a := Rule.eqZero (Rule.dot dv c.da) (d.alpha_zero m)
  have b := Rule.eqZero (Rule.dot dv (c.db w f.hw)) (d.beta_zero m f.hw)
  have s := f.rem_quad_eq g h c.mem x
  rw [eq_neg_of_add_eq_zero_left a,eq_neg_of_add_eq_zero_left b] at s
  unfold quadratic at s ⊢
  linarith

end Frame
end Six
end Rigidity.E3.Bad
