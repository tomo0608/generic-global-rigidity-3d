module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadBest

@[expose] public section

/-! JT Lemma 6.6(iv). The transverse variation transfers vanishing
of any old pair to all motions passing the linear condition. -/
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

lemma active_pair (best : Best G V S p) (ext : ∃ j ∈ nbr G V v, j ∉ S)
    (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v) (ne : i ≠ j) : sigma p q i j ≠ 0 := by
  intro z
  have all (y) (my : Motion (restrict G V) p y) : sigma p y i j = 0 := by
    obtain ⟨t,K,sk,f⟩ := s.unimotion s.hp m nt my
    have h : sigma p (y - t • q) i j = 0 := by
      rw [sigma,f i (mem_filter.mp hi).1,f j (mem_filter.mp hj).1]
      exact skew_pair sk _ _
    simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h z ⊢
    linear_combination h + t * z
  obtain ⟨r,mr,⟨K,sk,f⟩,act⟩ := s.free_pair best ext hi hj ne
  have k := (s.transfer_ker mr).mp (show Pass F S p r from
    ⟨K,fun _ h => f _ (s.marked.sub h),fun _ => ⟨sk,by rw [f _ s.marked.left]⟩⟩)
  obtain ⟨R,d,h,l,n⟩ := s.transverse m nt
  let u := second p v L r / second p v L d
  have t := all _ (s.extend_both (motion_sub h.motion mr u)
    (by rw [map_sub,map_smul,k,l,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]))
  have iv := (mem_erase.mp (nbr_subset hi)).1
  have jv := (mem_erase.mp (nbr_subset hj)).1
  have e := Rule.eqZero (R.add (Rule.dot (h.diff i iv) (h.rate j jv))
    (Rule.dot (h.diff j jv) (h.rate i iv))) z
  apply act
  simp only [sigma,Function.update_of_ne iv,Function.update_of_ne jv,Pi.sub_apply,Pi.smul_apply,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,zero_dotProduct,add_zero] at t e ⊢
  linear_combination t + u * e

end Star

lemma pass_zero (F : Form n) (S : Finset (Fin n)) (p : Config n 4) : Pass F S p 0 :=
  ⟨0,fun _ _ => by simp,fun _ => by simp⟩

def passSpace (F : Form n) (S : Finset (Fin n)) (p : Config n 4) : Submodule ℝ (Config n 4) where
  carrier := {q | Pass F S p q}
  zero_mem' := pass_zero _ _ _
  add_mem' := by
    intro q r h k
    simpa using pass_sub (show Pass F S p q from h) (show Pass F S p r from k) (-1)
  smul_mem' := by
    intro t q h
    simpa using pass_sub (pass_zero F S p) (show Pass F S p q from h) (-t)

lemma Mark.trivial (k : Mark F G V S p) (h : S ⊆ B) (sk : Aᵀ = -A) (f : Fits B p q A) :
    q ∈ passSpace F S p :=
  ⟨A,fun _ m => f _ (h (k.sub m)),fun _ => ⟨sk,by rw [f _ (h k.left)]⟩⟩

def domain (F : Form n) (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) :=
  FiveProof.motions G V p ⊓ passSpace F S p

open Module in
lemma domain_bound (hp : AlgebraicGeneric p) (big : 5 ≤ V.card)
    (m : Motion (restrict G V) p r) (no : ¬ Pass F S p r) :
    finrank ℝ (domain F G V S p) + rank G V + 7 ≤ finrank ℝ (cliqueSpace V p) + 3 * V.card := by
  have k : domain F G V S p < FiveProof.motions G V p :=
    lt_of_le_of_ne inf_le_left (fun eq => no ((show r ∈ domain F G V S p from eq.symm ▸
      (show r ∈ FiveProof.motions G V p from m)).2))
  have h := Submodule.finrank_lt_finrank_of_lt k
  have z := motion_excess hp big G
  omega

end Rigidity.E3.Bad
