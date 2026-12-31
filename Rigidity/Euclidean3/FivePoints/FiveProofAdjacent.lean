module

public import Rigidity.Euclidean3.FivePoints.FiveProofTransverse

@[expose] public section

/-! Two adjacent external five-stars. Extending after deleting both
centres requires one quadratic test per centre and a mixed test.
The two independent transverse variations eliminate the mixed test. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {L M : Config n 4 →ₗ[ℝ] Mat4}
open Star

def mixed (p : Config n 4) (i j : Fin n) (L M : Config n 4 →ₗ[ℝ] Mat4) :
    Config n 4 →ₗ[ℝ] ℝ where
  toFun q := p i ⬝ᵥ L q *ᵥ p j + p j ⬝ᵥ M q *ᵥ p i
  map_add' q r := by simp only [map_add,add_mulVec,dotProduct_add]; ring
  map_smul' t q := by
    simp only [map_smul,smul_mulVec,dotProduct_smul,RingHom.id_apply,smul_add]

namespace Star
variable (s : Star G V S p v w L) (u : Star G V S p w v M)
include s

omit s in
lemma old (i) (hi : i ∈ (nbr G V v).erase w) : i ∈ (V.erase v).erase w :=
  mem_erase.mpr ⟨(mem_erase.mp hi).1,nbr_subset (mem_erase.mp hi).2⟩

lemma old_motion (m : Motion (restrict G (V.erase w)) p q) :
    q v = -((L q)ᵀ *ᵥ p v) := by
  apply opposite s.hp s.four.ge (s.fit q)
  intro i hi
  have t := mem_filter.mp (mem_erase.mp hi).2
  exact m.2 _ _ ⟨mem_erase.mpr ⟨s.ne.symm,s.hv⟩,mem_erase.mpr
    ⟨(mem_erase.mp hi).1,t.1⟩,t.2⟩

include u

lemma double_extend (m : Motion (restrict G ((V.erase v).erase w)) p q)
    (a : second p v L q = 0) (b : second p w M q = 0) (c : mixed p v w L M q = 0) :
    AffineOn S p q := by
  let r := Function.update q w (-((M q)ᵀ *ᵥ p w))
  have mr : Motion (restrict G (V.erase v)) p r := by
    apply update_motion m
    · rw [polar_flip,neg_eq_zero]; exact b
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    have k : i ∈ (nbr G V w).erase v :=
      mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨(mem_erase.mp h).2,e⟩⟩
    rw [polar_flip,u.fit q _ k,neg_add_cancel]
  have x : Motion (restrict G V) p (Function.update r v (-((L q)ᵀ *ᵥ p v))) := by
    apply update_motion mr
    · rw [polar_flip,neg_eq_zero]; exact a
    intro i hi
    rw [polar_flip]
    by_cases e : i = w
    · subst i
      change _ + p v ⬝ᵥ Function.update q w _ w = 0
      rw [Function.update_self,polar_flip]
      change p v ⬝ᵥ L q *ᵥ p w + p w ⬝ᵥ M q *ᵥ p v = 0 at c
      linarith
    rw [show r i = q i from Function.update_of_ne e _ _,s.fit q i (mem_erase.mpr ⟨e,hi⟩),
      neg_add_cancel]
  exact affine_restore u.out (affine_restore s.out (s.aff.1 _ x))

lemma axis (jt : Source.jt44) :
    ∃ r, Motion (restrict G ((V.erase v).erase w)) p r ∧ AffineOn S p r ∧
      second p v L r ≠ 0 ∧ second p w M r = 0 ∧ mixed p v w L M r = 0 := by
  obtain ⟨q,m,nt⟩ := s.aff.2
  obtain ⟨_,r,h,z,nz⟩ := s.transverse jt m nt
  refine ⟨r,restrict_motion h.motion _,h.aff,nz,?_,?_⟩
  · have t := h.motion.1 w
    rw [u.old_motion h.motion,polar_flip,neg_eq_zero] at t
    exact t
  change p v ⬝ᵥ (r w - L r *ᵥ p w) = 0 at z
  rw [dotProduct_sub,u.old_motion h.motion,polar_flip] at z
  change p v ⬝ᵥ L r *ᵥ p w + p w ⬝ᵥ M r *ᵥ p v = 0
  linarith

lemma mixed_zero (jt : Source.jt44) (m : Motion (restrict G ((V.erase v).erase w)) p q)
    (af : AffineOn S p q) : mixed p v w L M q = 0 := by
  by_contra bad
  obtain ⟨r,mr,ar,a,b,c⟩ := s.axis u jt
  obtain ⟨t,mt,at',d,e,f⟩ := u.axis s jt
  rw [erase_right_comm] at mt
  have f' : mixed p v w L M t = 0 := (add_comm _ _).trans f
  obtain ⟨k,mk,no⟩ := s.deleted s.hp s.hv s.out (H := G) (fun _ h => restrict_motion h v)
  let x := mixed p v w L M k / mixed p v w L M q
  let k' := k - x • q
  let y := second p v L k' / second p v L r
  let k'' := k' - y • r
  let z := second p w M k'' / second p w M t
  have mx := motion_sub m (restrict_motion mk w) x
  have my := motion_sub mr mx y
  have mz := motion_sub mt my z
  have firstZero : second p v L (k'' - z • t) = 0 := by
    change second p v L (k' - y • r - z • t) = 0
    rw [map_sub,map_sub,map_smul,map_smul,e,smul_zero,sub_zero,smul_eq_mul,
      div_mul_cancel₀ _ a,sub_self]
  have secondZero : second p w M (k'' - z • t) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ d,sub_self]
  have lastZero : mixed p v w L M (k'' - z • t) = 0 := by
    change mixed p v w L M (k - x • q - y • r - z • t) = 0
    rw [map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,c,f',smul_zero,smul_zero,sub_zero,sub_zero,
      smul_eq_mul,div_mul_cancel₀ _ bad,sub_self]
  exact no (affine_back (affine_back (affine_back
    (s.double_extend u mz firstZero secondZero lastZero) at') ar) af)

end Star
end Rigidity.E3.FiveProof
