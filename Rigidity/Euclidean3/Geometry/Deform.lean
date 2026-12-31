module

public import Rigidity.Euclidean3.Stress.Gale
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! A polynomial lifting lemma. Clear the minor used to solve
a full row rank system, retaining the initial vector at t = 0. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.Gale
variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev P := Polynomial ℝ
def ev (t : ℝ) : P →+* ℝ := Polynomial.evalRingHom t

@[simp] lemma evC (t x : ℝ) : ev t (C x) = x := by simp [ev]
@[simp] lemma evX (t : ℝ) : ev t X = t := by simp [ev]

omit [Fintype ι] in
lemma ev_vec (t : ℝ) (A : Matrix ι κ P) (x : κ → P) :
    (ev t) ∘ (A *ᵥ x) = A.map (ev t) *ᵥ ((ev t) ∘ x) :=
  funext fun _ => (ev t).map_mulVec _ _ _

lemma lift_vector [DecidableEq ι] (A : Matrix ι κ P) (x : κ → ℝ)
    (sur : ∃ R : Matrix κ ι ℝ, A.map (ev 0) * R = 1)
    (h : A.map (ev 0) *ᵥ x = 0) :
    ∃ y : κ → P, (ev 0) ∘ y = x ∧ A *ᵥ y = 0 := by
  obtain ⟨R,r⟩ := sur
  let B := R.map (C : ℝ →+* P)
  let D := A * B
  have b : B.map (ev 0) = R := by ext; simp [B]
  have d : ev 0 D.det = 1 := by rw [RingHom.map_det,RingHom.mapMatrix_apply,show D = _ from rfl,
    Matrix.map_mul,b,r,det_one]
  let v := (C : ℝ →+* P) ∘ x
  have c : ev 0 ∘ v = x := funext fun _ => evC _ _
  let w := A *ᵥ v
  have k : ev 0 ∘ w = 0 := by rw [show w = _ from rfl,ev_vec,c,h]
  let y := D.det • v - (B * D.adjugate) *ᵥ w
  refine ⟨y,?_,?_⟩
  · have z := ev_vec 0 (B * D.adjugate) w
    rw [k,mulVec_zero] at z
    funext j
    change ev 0 (D.det * v j - ((B * D.adjugate) *ᵥ w) j) = _
    rw [map_sub,map_mul,d,one_mul,show ev 0 (v j) = x j from congrFun c j,
      show ev 0 (((B * D.adjugate) *ᵥ w) j) = 0 from congrFun z j,sub_zero]
  change A *ᵥ (D.det • v - (B * D.adjugate) *ᵥ w) = 0
  rw [mulVec_sub,mulVec_smul,mulVec_mulVec,← Matrix.mul_assoc,mul_adjugate,smul_mulVec,
    one_mulVec]
  exact sub_self _

end Rigidity.E3.Gale
