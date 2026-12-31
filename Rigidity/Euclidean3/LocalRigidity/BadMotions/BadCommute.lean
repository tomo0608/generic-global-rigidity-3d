module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadAdjacent

@[expose] public section

/-! JT Lemma 5.4 with one auxiliary affine condition. The commutator
preserves the auxiliary condition because both motions interpolate. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star

lemma aff_commutator (hp : AlgebraicGeneric p) (mq : Motion G p q) (mr : Motion G p r)
    (aq : AffineOn B p q) (pq : Pinned D q) (ar : AffineOn B p r) (pr : Pinned D r)
    (all : ∀ t, Motion G p t → AffineOn B p t → Pinned D t → p b ⬝ᵥ t a = 0) (x : Point 4) :
    (x ⬝ᵥ r b) * (x ⬝ᵥ q a) = (x ⬝ᵥ q b) * (x ⬝ᵥ r a) := by
  obtain ⟨A,f⟩ := aq
  obtain ⟨M,g⟩ := ar
  obtain ⟨P,dq,dA,dp,hq,da⟩ := vary_rule hp x r q A
  obtain ⟨Q,dr,dM,ep,hr,dm⟩ := vary_rule hp x q r M
  have af : AffineOn B p (dq - dr) := by
    refine ⟨A * (vecMulVec x x * M) + dA - (M * (vecMulVec x x * A) + dM),fun i hi => ?_⟩
    rw [Pi.sub_apply,Rule.vecEq (hq i) (Rule.mv da (dp i)) (f i hi),
      Rule.vecEq (hr i) (Rule.mv dm (ep i)) (g i hi)]
    simp only [vary,g i hi,f i hi,sub_mulVec,add_mulVec,← mulVec_mulVec,Five.outer_apply]
  have ms : Motion G p (dq - dr) := by
    constructor
    · intro i
      have z := Rule.eqZero (Rule.dot (dp i) (hq i)) (mq.1 i)
      have t := Rule.eqZero (Rule.dot (ep i) (hr i)) (mr.1 i)
      rw [vary_symm] at z
      rw [Pi.sub_apply,dotProduct_sub]
      linarith
    intro i j e
    have z := Rule.eqZero (P.add (Rule.dot (dp i) (hq j)) (Rule.dot (dp j) (hq i))) (mq.2 i j e)
    have t := Rule.eqZero (Q.add (Rule.dot (ep i) (hr j)) (Rule.dot (ep j) (hr i))) (mr.2 i j e)
    rw [vary_symm,vary_symm x r q j i] at z
    simp only [sigma,Pi.sub_apply,dotProduct_sub]
    linarith
  have ps : Pinned D (dq - dr) := by
    intro i hi
    rw [Pi.sub_apply,Rule.vecEq (hq i) (show P.vec 0 0 from fun _ => P.zero) (pq i hi),
      Rule.vecEq (hr i) (show Q.vec 0 0 from fun _ => Q.zero) (pr i hi),sub_zero]
  have l := Rule.eqZero (Rule.dot (dp b) (hq a)) (all _ mq ⟨A,f⟩ pq)
  have k := Rule.eqZero (Rule.dot (ep b) (hr a)) (all _ mr ⟨M,g⟩ pr)
  have h := all _ ms af ps
  simp only [Pi.sub_apply,dotProduct_sub,vary,smul_dotProduct,smul_eq_mul] at l k h
  linarith

lemma aff_ratio_test (hp : AlgebraicGeneric p) (mq : Motion G p q) (aq : AffineOn B p q) (pq : Pinned D q)
    (active : q a ≠ 0) (eq : q b = ρ • q a)
    (all : ∀ t, Motion G p t → AffineOn B p t → Pinned D t → p b ⬝ᵥ t a = 0)
    (mr : Motion G p r) (ar : AffineOn B p r) (pr : Pinned D r) : r b = ρ • r a := by
  apply sub_eq_zero.mp
  apply test_zero active
  intro x
  have c := aff_commutator hp mq mr aq pq ar pr all x
  rw [eq,dotProduct_smul,smul_eq_mul] at c
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linear_combination c


end Rigidity.E3.Bad
