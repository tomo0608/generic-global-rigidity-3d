module

public import Rigidity.Euclidean3.FivePoints.FiveProofRemainder

@[expose] public section

/-! The moving-pair condition excludes a linear factor of the quadric
on Y. It also forces the two tests to have independent evaluations on
the two-dimensional kernel at some second position. -/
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

lemma no_product (jt : Source.jt44) (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (A B : Point 4) (e : ∀ x, quadratic (d.L q) x = (x ⬝ᵥ A) * (x ⬝ᵥ B)) : False := by
  have z (i) (hi : i ∈ Y₁) : quadratic (d.L q) (p i) = 0 := by
    rw [quadratic,← d.s.fit q i hi]; exact m.1 i
  have pair (i) (hi : i ∈ Y₁) (j) (hj : j ∈ Y₁) (ne : i ≠ j)
      (h : quadratic (d.L q) (p i + p j) = 0) : False := by
    apply d.active jt m nt hi hj ne
    change p i ⬝ᵥ d.L q *ᵥ p j + p j ⬝ᵥ d.L q *ᵥ p i = 0
    have a := z i hi
    have b := z j hj
    simp only [quadratic,mulVec_add,add_dotProduct,dotProduct_add] at h a b
    linarith
  let P := fun i => p i ⬝ᵥ A = 0
  have count := card_filter_add_card_filter_not (s := Y₁) P
  rw [d.s.four] at count
  by_cases h : 1 < ((Y₁).filter P).card
  · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h
    apply pair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
    rw [e,add_dotProduct,(show p i ⬝ᵥ A = 0 from (mem_filter.mp hi).2),
      (show p j ⬝ᵥ A = 0 from (mem_filter.mp hj).2),add_zero,zero_mul]
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp
    (show 1 < ((Y₁).filter fun i => ¬ P i).card by omega)
  have other (k) (hk : k ∈ (Y₁).filter fun i => ¬ P i) : p k ⬝ᵥ B = 0 := by
    obtain ⟨u,v⟩ := mem_filter.mp hk
    exact (mul_eq_zero.mp ((e (p k)).symm.trans (z k u))).resolve_left v
  apply pair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
  rw [e,add_dotProduct,add_dotProduct,other _ hi,other _ hj,add_zero,mul_zero]

end Six

lemma dense_linear (A B : Point 4) (nz : A ≠ 0)
    (h : ∀ x, (x ⬝ᵥ A) * (x ⬝ᵥ B) = 0) : B = 0 := by
  have e : A ⬝ᵥ B = 0 := (mul_eq_zero.mp (h A)).resolve_left (fun z => nz (Four.dot_self_zero z))
  apply Four.dot_self_zero
  by_cases b : B ⬝ᵥ A = 0
  · have x := h (B+A)
    rw [add_dotProduct,add_dotProduct,e,b,zero_add,add_zero] at x
    exact (mul_eq_zero.mp x).resolve_left (fun z => nz (Four.dot_self_zero z))
  exact (mul_eq_zero.mp (h B)).resolve_left b

lemma det_kernel (A B C D x : Point 4) (a : x ⬝ᵥ A ≠ 0) (c : x ⬝ᵥ C = 0)
    (ind : ∀ t : ℝ, B ≠ t • A)
    (h : ∀ y, (y ⬝ᵥ A) * (y ⬝ᵥ D) = (y ⬝ᵥ B) * (y ⬝ᵥ C)) : C = 0 ∧ D = 0 := by
  have b : x ⬝ᵥ D = 0 := (mul_eq_zero.mp ((h x).trans (by rw [c,mul_zero]))).resolve_left a
  have r (y) : (x ⬝ᵥ A) * (y ⬝ᵥ D) = (x ⬝ᵥ B) * (y ⬝ᵥ C) := by
    have w := h (x+y)
    simp only [add_dotProduct,c,b,zero_add] at w
    linear_combination w - h y
  have z : (x ⬝ᵥ A) • B - (x ⬝ᵥ B) • A ≠ 0 := by
    intro k
    apply ind ((x ⬝ᵥ B) / (x ⬝ᵥ A))
    rw [div_eq_inv_mul,← smul_smul,← sub_eq_zero.mp k,inv_smul_smul₀ a]
  have e : C = 0 := by
    apply dense_linear _ _ z
    intro y
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    linear_combination (y ⬝ᵥ A) * r y - (x ⬝ᵥ A) * h y
  refine ⟨e,Four.dot_self_zero ?_⟩
  have k := r D
  rw [e,dotProduct_zero,mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_left a

namespace Six
namespace Frame
variable {d : Six G V S p u v a M} (f : Frame d w)
include f

lemma K_row (m : q ∈ d.K) (x : Point 4) :
    quadratic (d.L q) x =
      (f.coef d.L f.y ⬝ᵥ x) * (x ⬝ᵥ d.alpha q) + (f.coef d.L f.z ⬝ᵥ x) * (x ⬝ᵥ d.beta w q) := by
  have z := f.rem_quad_eq (d.quadY f.jt) (fun _ e => f.cancel (d.quadY f.jt) e) m.1 x
  rw [d.alpha_zero m,d.beta_zero f.jt m f.hw,zero_mul,zero_mul,add_zero,rem_quad] at z
  linarith

lemma independent_eval :
    ∃ (x : Point 4) (q r : Config n 4), q ∈ d.K ∧ r ∈ d.K ∧
      (x ⬝ᵥ d.alpha q) * (x ⬝ᵥ d.beta w r) ≠ (x ⬝ᵥ d.beta w q) * (x ⬝ᵥ d.alpha r) := by
  obtain ⟨q,m,nt⟩ := d.s.aff.2
  have k := d.K_of_motion m
  have nz : d.alpha q ≠ 0 := by
    intro z
    apply d.no_product f.jt m nt (f.coef d.L f.z) (d.beta w q)
    intro x
    rw [f.K_row k,z,dotProduct_zero,mul_zero,zero_add,dotProduct_comm _ x]
  have ind (t : ℝ) : d.beta w q ≠ t • d.alpha q := by
    intro e
    apply d.no_product f.jt m nt (f.coef d.L f.y + t • f.coef d.L f.z) (d.alpha q)
    intro x
    rw [f.K_row k,e,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm (f.coef d.L f.y) x,dotProduct_comm (f.coef d.L f.z) x]
    ring
  by_contra! dep
  let H := line d.alpha (d.alpha q)
  have small : d.K ⊓ LinearMap.ker H ≤ cliqueSpace ((V.erase u).erase v) p := by
    intro r mr
    obtain ⟨a,b⟩ := det_kernel (d.alpha q) (d.beta w q) (d.alpha r) (d.beta w r)
      (d.alpha q) (fun e => nz (Four.dot_self_zero e)) mr.2 ind (fun x => dep x q r k mr.1)
    apply d.skew_kernel f.jt mr.1
    apply skew_of_quadratic
    intro x
    rw [f.K_row mr.1,a,b,dotProduct_zero,mul_zero,mul_zero,add_zero]
  have h := map_null d.K H
  have l := Submodule.finrank_mono small
  have t := d.dimK f.jt
  have u : finrank ℝ (d.K.map H) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  omega

end Frame
end Six
end Rigidity.E3.FiveProof
