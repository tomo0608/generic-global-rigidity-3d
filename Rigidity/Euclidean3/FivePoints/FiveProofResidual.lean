module

public import Rigidity.Euclidean3.FivePoints.FiveProofRigid
public import Rigidity.Euclidean3.LocalRigidity.JT42

@[expose] public section

/-! The two scalar extension tests at a vertex with five neighbours. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V B : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {A : Mat4}

structure Star (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) (v w : Fin n)
    (L : Config n 4 →ₗ[ℝ] Mat4) : Prop extends Minimal G V S p where
  hp : AlgebraicGeneric p
  hv : v ∈ V
  out : v ∉ S
  degreeFive : (nbr G V v).card = 5
  hw : w ∈ nbr G V v
  fit : ∀ q, Fits ((nbr G V v).erase w) p q (L q)

namespace Star
variable {L : Config n 4 →ₗ[ℝ] Mat4} (s : Star G V S p v w L)
include s

lemma four : ((nbr G V v).erase w).card = 4 := by
  rw [card_erase_of_mem s.hw,s.degreeFive]

lemma ne : w ≠ v := (mem_erase.mp (nbr_subset s.hw)).1

lemma adj : (restrict G V).Adj v w := ⟨s.hv,mem_filter.mp s.hw⟩

omit s in
def residual (p : Config n 4) (w : Fin n) (L : Config n 4 →ₗ[ℝ] Mat4) :
    Config n 4 →ₗ[ℝ] Point 4 where
  toFun q := q w - L q *ᵥ p w
  map_add' q r := by simp only [Pi.add_apply,map_add,add_mulVec]; abel
  map_smul' t q := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sub,smul_mulVec]

omit s in
def first (p : Config n 4) (v w : Fin n) (L : Config n 4 →ₗ[ℝ] Mat4) :
    Config n 4 →ₗ[ℝ] ℝ where
  toFun q := p v ⬝ᵥ residual p w L q
  map_add' q r := by rw [map_add,dotProduct_add]
  map_smul' t q := by rw [map_smul,dotProduct_smul]; rfl

omit s in
def second (p : Config n 4) (v : Fin n) (L : Config n 4 →ₗ[ℝ] Mat4) :
    Config n 4 →ₗ[ℝ] ℝ where
  toFun q := quadratic (L q) (p v)
  map_add' q r := by rw [map_add,quadratic,add_mulVec,dotProduct_add]; rfl
  map_smul' t q := by rw [map_smul,quadratic,smul_mulVec,dotProduct_smul]; rfl

lemma extend_both (m : Motion (restrict G (V.erase v)) p q)
    (a : first p v w L q = 0) (b : second p v L q = 0) :
    Motion (restrict G V) p (Function.update q v (-((L q)ᵀ *ᵥ p v))) := by
  apply update_motion m
  · rw [polar_flip,neg_eq_zero]; exact b
  intro i hi
  rw [polar_flip]
  by_cases e : i = w
  · subst i
    change p v ⬝ᵥ (q w - L q *ᵥ p w) = 0 at a
    rw [dotProduct_sub] at a
    linarith
  rw [s.fit q i (mem_erase.mpr ⟨e,hi⟩),neg_add_cancel]

lemma zero_tests (m : Motion (restrict G V) p q) :
    first p v w L q = 0 ∧ second p v L q = 0 := by
  have op := opposite s.hp s.four.ge (s.fit q) (i := v)
    (fun i hi => m.2 v i ⟨s.hv,mem_filter.mp (mem_erase.mp hi).2⟩)
  have a := m.2 v w s.adj
  have b := m.1 v
  rw [sigma,op,polar_flip] at a
  rw [op,polar_flip,neg_eq_zero] at b
  refine ⟨?_,b⟩
  change p v ⬝ᵥ (q w - L q *ᵥ p w) = 0
  rwa [dotProduct_sub,sub_eq_add_neg]

omit s in
lemma affine_sub (af : AffineOn S p q) (ag : AffineOn S p r) (t : ℝ) :
    AffineOn S p (q - t • r) := by
  obtain ⟨A,f⟩ := af
  obtain ⟨B,g⟩ := ag
  refine ⟨A - t • B,fun i hi => ?_⟩
  rw [Pi.sub_apply,Pi.smul_apply,f i hi,g i hi,sub_mulVec,smul_mulVec]

omit s in
lemma affine_back {t : ℝ} (af : AffineOn S p (q - t • r)) (ag : AffineOn S p r) :
    AffineOn S p q := by
  obtain ⟨A,f⟩ := af
  obtain ⟨B,g⟩ := ag
  refine ⟨A + t • B,fun i hi => ?_⟩
  have h := f i hi
  rw [Pi.sub_apply,Pi.smul_apply,g i hi] at h
  rw [add_mulVec,smul_mulVec,← h,sub_add_cancel]

lemma nonaffine_zero {H : Graph n}
    (incl : ∀ q, Motion (restrict G V) p q → Motion (restrict H (V.erase v)) p q)
    (m : Motion (restrict H (V.erase v)) p q) (a : AffineOn S p q)
    (nz : first p v w L q ≠ 0) :
    ∃ r, Motion (restrict H (V.erase v)) p r ∧ ¬ AffineOn S p r ∧ first p v w L r = 0 := by
  obtain ⟨r,mr,bad⟩ := s.deleted s.hp s.hv s.out incl
  let t := first p v w L r / first p v w L q
  exact ⟨_,motion_sub m mr t,fun h => bad (affine_back h a),by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]⟩

lemma first_controls (m : Motion (restrict G (V.erase v)) p q)
    (a : AffineOn S p q) (nz : first p v w L q ≠ 0)
    (mr : Motion (restrict G (V.erase v)) p r) (ar : AffineOn S p r)
    (zero : first p v w L r = 0) : second p v L r = 0 := by
  obtain ⟨u,mu,bad,z⟩ := s.nonaffine_zero (H := G) (fun _ h => restrict_motion h _) m a nz
  by_contra ne
  let t := second p v L u / second p v L r
  have x : first p v w L (u - t • r) = 0 := by rw [map_sub,map_smul,z,zero,smul_zero,sub_zero]
  have y : second p v L (u - t • r) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]
  exact bad (affine_back (affine_restore s.out (s.aff.1 _
    (s.extend_both (motion_sub mr mu t) x y))) ar)

lemma test_ratio (m : Motion (restrict G (V.erase v)) p q)
    (a : AffineOn S p q) (nz : first p v w L q ≠ 0)
    (mr : Motion (restrict G (V.erase v)) p r) (ar : AffineOn S p r) :
    second p v L r = first p v w L r / first p v w L q * second p v L q := by
  let t := first p v w L r / first p v w L q
  have z := s.first_controls m a nz (motion_sub m mr t) (affine_sub ar a t)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z
  exact z

end Star
end Rigidity.E3.FiveProof
