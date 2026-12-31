module

public import Rigidity.Euclidean3.FivePoints.FiveProofTransfer

@[expose] public section

/-! At an external five-star the first obstruction vanishes on all
motions, and the quadratic obstruction has a nonzero first variation. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {L : Config n 4 →ₗ[ℝ] Mat4}
  (s : Star G V S p v w L)
include s

lemma fitted (jt : Source.jt44) (m : Motion (restrict G V) p q) :
    Fits (nbr G V v) p q (L q) := by
  obtain ⟨A,f⟩ := (s.transfer jt s.hp s.hv ⟨s.out,s.degreeFive⟩).1 _ m
  rw [fits_eq s.hp s.four.ge (s.fit q) (show Fits _ p q A from
    fun i hi => f i (mem_erase.mp hi).2)]
  exact f

lemma no_residual (jt : Source.jt44) (m : Motion (restrict G V) p q) :
    residual p w L q = 0 := sub_eq_zero.mpr (s.fitted jt m w s.hw)

lemma polar_scale (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (mr : Motion (restrict G (V.erase v)) p r)
    (k : first p v w L r = 0) (j : second p v L r = 0) :
    ∃ t : ℝ, polar (L r) (p v) = t • polar (L q) (p v) := by
  obtain ⟨t,K,sk,f⟩ := s.unimotion s.hp m nt (s.extend_both mr k j)
  have g (i) (hi : i ∈ nbr G V v) : (r - t • q) i = K *ᵥ p i := by
    simpa only [Pi.sub_apply,Function.update_of_ne (mem_erase.mp (nbr_subset hi)).1]
      using f i (mem_filter.mp hi).1
  have eq : L (r - t • q) = K := fits_eq s.hp s.four.ge (s.fit _)
    (fun i hi => g i (mem_erase.mp hi).2)
  rw [map_sub,map_smul] at eq
  have a : L r = K + t • L q := sub_eq_iff_eq_add.mp eq
  refine ⟨t,?_⟩
  simp only [polar,a,transpose_add,transpose_smul,sk,add_mulVec,smul_mulVec,
    neg_mulVec,smul_add]
  abel

lemma polar_ne (jt : Source.jt44) (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) :
    polar (L q) (p v) ≠ 0 := by
  intro zero
  apply s.four_active m nt
  refine ⟨L q,skew_of_quadratic ?_,s.fit q⟩
  intro x
  obtain ⟨R,r,h⟩ := s.varied m x
  obtain ⟨t,k⟩ := s.polar_scale m nt h.motion
    (by simpa only [s.no_residual jt m,dotProduct_zero,add_zero] using h.one)
    (by simpa only [zero,dotProduct_zero,add_zero] using h.two)
  have z := Rule.vecEq h.dc (show R.vec 0 0 from fun _ => R.zero) zero
  rw [k,zero,smul_zero,add_zero] at z
  have e := polar_eval (L q) x x
  rw [z,dotProduct_zero] at e
  unfold quadratic
  linarith

lemma transverse (jt : Source.jt44) (m : Motion (restrict G V) p q)
    (nt : ¬ TrivialOn S p q) :
    ∃ R r, Variation G V S p v w L q (polar (L q) (p v)) R r ∧
      first p v w L r = 0 ∧ second p v L r ≠ 0 := by
  obtain ⟨R,r,h⟩ := s.varied m (polar (L q) (p v))
  refine ⟨R,r,h,by simpa only [s.no_residual jt m,dotProduct_zero,add_zero] using h.one,?_⟩
  intro e
  have t := h.two
  rw [e,zero_add] at t
  exact s.polar_ne jt m nt (Four.dot_self_zero t)

lemma transfer_ker (jt : Source.jt44) (mr : Motion (restrict G (V.erase v)) p r) :
    AffineOn S p r ↔ first p v w L r = 0 := by
  obtain ⟨q,m,nt⟩ := s.aff.2
  obtain ⟨R,d,h,z,nz⟩ := s.transverse jt m nt
  constructor
  · intro a
    by_contra bad
    exact nz (s.first_controls mr a bad h.motion h.aff z)
  intro k
  let t := second p v L r / second p v L d
  have b := s.extend_both (motion_sub h.motion mr t)
    (by rw [map_sub,map_smul,k,z,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
  exact affine_back (affine_restore s.out (s.aff.1 _ b)) h.aff

lemma transfer_equiv (jt : Source.jt44) (mr : Motion (restrict G (V.erase v)) p r) :
    AffineOn S p r ↔ AffineOn (nbr G V v) p r := by
  rw [s.transfer_ker jt mr]
  constructor
  · intro k
    obtain ⟨q,m,nt⟩ := s.aff.2
    obtain ⟨R,d,h,z,nz⟩ := s.transverse jt m nt
    let t := second p v L r / second p v L d
    have b := s.extend_both (motion_sub h.motion mr t)
      (by rw [map_sub,map_smul,k,z,smul_zero,sub_zero])
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
    have no : v ∉ nbr G V v := fun e => notMem_erase _ _ (nbr_subset e)
    refine affine_back (r := d) (t := t) (affine_restore no ⟨_,s.fitted jt b⟩) ⟨L d,?_⟩
    intro i hi
    by_cases e : i = w
    · subst i
      exact sub_eq_zero.mp (Rule.vecEq h.db (show R.vec 0 0 from fun _ => R.zero)
        (s.no_residual jt m))
    exact s.fit d i (mem_erase.mpr ⟨e,hi⟩)
  rintro ⟨A,g⟩
  have e := fits_eq s.hp s.four.ge (s.fit r) (show Fits _ p r A from
    fun i hi => g i (mem_erase.mp hi).2)
  change p v ⬝ᵥ (r w - L r *ᵥ p w) = 0
  rw [e,g w s.hw,sub_self,dotProduct_zero]

end Rigidity.E3.FiveProof.Star
