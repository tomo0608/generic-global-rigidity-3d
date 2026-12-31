module

public import Rigidity.Euclidean3.FivePoints.FiveProofRaw

@[expose] public section

/-! A simultaneous form of the span argument. A changing ratio would
put all the first gradients in one fixed line. -/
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


lemma kernel_cut (jt : Source.jt44) (l : Config n 4 →ₗ[ℝ] ℝ) :
    ∃ q ∈ d.K, l q = 0 ∧ q ∉ C₁ := by
  by_contra! no
  have small : d.K ⊓ LinearMap.ker l ≤ C₁ := fun q m => no q m.1 m.2
  have h := map_null d.K l
  have e := Submodule.finrank_mono small
  have x := d.dimK jt
  have b : finrank ℝ (d.K.map l) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  omega

omit d
namespace Raw
variable {d : Six G V S p u v a M} (f : Raw d)
  {D H : Fin n → Config n 4 →ₗ[ℝ] ℝ}
  (inj : ∀ q ∈ d.K, (∀ i ∈ T, H i q = 0) → q ∈ cliqueSpace ((V.erase u).erase v) p)

def grad (l : Config n 4 →ₗ[ℝ] ℝ) (q : Config n 4) :=
  l f.y • d.alpha q + l f.z • polar (d.X q) (p v)

include f inj

lemma constant_ratio (N : Point 4) (rel : ∀ i ∈ T, ∀ q ∈ d.K, f.grad (D i) q = H i q • N) :
    N = 0 := by
  by_contra nz
  obtain ⟨q,m,h,nt⟩ := d.kernel_cut f.jt (line d.alpha N)
  change N ⬝ᵥ d.alpha q = 0 at h
  obtain ⟨j,hj,nj⟩ : ∃ j ∈ T, H j q ≠ 0 := by
    by_contra! no
    exact nt (inj q m no)
  have nn : N ⬝ᵥ N ≠ 0 := fun e => nz (Four.dot_self_zero e)
  have z : D j f.z ≠ 0 := by
    intro k
    have t := congrArg (fun x => N ⬝ᵥ x) (rel j hj q m)
    simp only [grad,k,zero_smul,add_zero,dotProduct_smul,smul_eq_mul,h,mul_zero] at t
    exact mul_ne_zero nj nn t.symm
  have aq : d.alpha q ⬝ᵥ d.alpha q ≠ 0 :=
    fun e => nt (d.alpha_kernel f.jt m (Four.dot_self_zero e))
  obtain ⟨r,mr,t,non⟩ := d.kernel_cut f.jt (H j)
  apply non
  apply inj r mr
  intro i hi
  have vanish (k) (hk : k ∈ T) :
      D k f.y * (d.alpha q ⬝ᵥ d.alpha q) +
      D k f.z * (d.alpha q ⬝ᵥ polar (d.X q) (p v)) = 0 := by
    have x := congrArg (fun y => d.alpha q ⬝ᵥ y) (rel k hk q m)
    simpa only [grad,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm (d.alpha q) N,
      h,mul_zero] using x
  have e : D j f.z * D i f.y = D i f.z * D j f.y := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (D j f.z * D i f.y - D i f.z * D j f.y) *
        (d.alpha q ⬝ᵥ d.alpha q) = 0 from ?_)).resolve_right aq
    linear_combination D j f.z * vanish i hi - D i f.z * vanish j hj
  have b (k) (hk : k ∈ T) := congrArg (fun y => N ⬝ᵥ y) (rel k hk r mr)
  have l := b i hi
  have u := b j hj
  simp only [grad,dotProduct_add,dotProduct_smul,smul_eq_mul,t,zero_mul] at l u
  apply (mul_eq_zero.mp (show (D j f.z * (N ⬝ᵥ N)) * H i r = 0 from ?_)).resolve_left
    (mul_ne_zero z nn)
  linear_combination -D j f.z * l + D i f.z * u + (N ⬝ᵥ d.alpha r) * e

lemma vanish (zero : ∀ i ∈ T, ∀ q ∈ d.K, D i q = 0)
    (diff : ∀ q ∈ d.K, ∀ r ∈ d.K, ∀ x : Point 4, ∃ t : ℝ, ∀ i ∈ T,
      x ⬝ᵥ f.grad (D i) q = H i q * t ∧ x ⬝ᵥ f.grad (D i) r = H i r * t) :
    ∀ i ∈ T, ∀ q ∈ W₁, D i q = 0 := by
  obtain ⟨r,mr,_,nt⟩ := d.kernel_cut f.jt 0
  obtain ⟨j,hj,nj⟩ : ∃ j ∈ T, H j r ≠ 0 := by
    by_contra! no
    exact nt (inj r mr no)
  let N := (H j r)⁻¹ • f.grad (D j) r
  have rel (i) (hi : i ∈ T) (q) (m : q ∈ d.K) : f.grad (D i) q = H i q • N := by
    funext k
    obtain ⟨t,h⟩ := diff q m r mr (Pi.single k 1)
    have a := (h i hi).1
    have b := (h j hj).2
    rw [single_dotProduct,one_mul] at a b
    simp only [N,Pi.smul_apply,smul_eq_mul,a,b,inv_mul_cancel_left₀ nj]
  have n := f.constant_ratio inj N rel
  intro i hi q m
  have e (r) (mr : r ∈ d.K) : D i f.y • d.alpha r + D i f.z • polar (d.X r) (p v) = 0 := by
    rw [← grad,rel i hi _ mr,n,smul_zero]
  have y : D i f.z = 0 := by
    by_contra nz
    apply f.not_scale (-(D i f.z)⁻¹ * D i f.y)
    intro t mt
    have u := eq_neg_of_add_eq_zero_right (e _ mt)
    rw [← smul_smul,neg_smul,← smul_neg,← u,inv_smul_smul₀ nz]
  have a : D i f.y = 0 := by
    have z := e r mr
    rw [y,zero_smul,add_zero] at z
    exact (smul_eq_zero.mp z).resolve_right (fun h => nt (d.alpha_kernel f.jt mr h))
  rw [f.equation _ (zero i hi) m,y,a,mul_zero,mul_zero,add_zero]

end Raw
end Six
end Rigidity.E3.FiveProof
