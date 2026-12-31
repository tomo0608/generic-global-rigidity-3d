module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadRedirect

@[expose] public section

/-! Transfer of the marked affine condition after redirecting a star. -/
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

lemma affine_test (af : BadA (motions G V p) S p) (m : Motion (restrict G (V.erase v)) p q) :
    AffineOn S p q ↔ first p v w L q = 0 := by
  obtain ⟨⟨a,r,mr,nt⟩,i,hi,j,hj,ne,z⟩ := af
  let Y : Form n := ⟨S,i,j⟩
  have k : Mark Y G V S p := by
    refine ⟨Subset.refl _,hi,hj,fun x mx => ?_,?_⟩
    · obtain ⟨M,g⟩ := a _ mx
      exact ⟨M,g,fun h => False.elim (h rfl)⟩
    intro u H hu out le incl
    have sub : S ⊆ V.erase u := fun _ h => mem_erase.mpr ⟨fun e => out (e ▸ h),s.sub h⟩
    by_contra! all
    apply s.minimal _ (card_erase_lt_of_mem hu) H S
    refine ⟨sub,s.size,.inl ⟨⟨?_,r,incl _ mr,nt⟩,i,hi,j,hj,ne,fun x mx =>
      mx.2 _ _ ⟨sub hi,sub hj,le (s.saturated i hi j hj ne z)⟩⟩⟩
    intro x mx
    obtain ⟨M,f,_⟩ := all _ mx
    exact ⟨M,f⟩
  have t : Star Y G V S p v w L := ⟨s.toMinimal,k,s.hp,s.hv,s.out,s.degreeFive,s.hw,s.fit⟩
  rw [← t.transfer_ker m]
  exact ⟨fun ⟨K,g⟩ => ⟨K,g,fun h => False.elim (h rfl)⟩,fun ⟨K,g,_⟩ => ⟨K,g⟩⟩

omit s in
lemma redirected_old (m : Motion (restrict (redirect G V S v) V) p q) :
    Motion (restrict G (V.erase v)) p q := by
  rw [← redirect_old G V S v]
  exact restrict_motion m v

lemma redirected_edge (m : Motion (restrict (redirect G V S v) V) p q)
    (hi : i ∈ S) : sigma p q v i = 0 := by
  have h : i ∈ nbr (redirect G V S v) V v := by rw [redirect_nbr _ s.sub s.out]; exact hi
  exact m.2 v i ⟨s.hv,mem_filter.mp h⟩

lemma redirected_affine (af : BadA (motions G V p) S p)
    (m : Motion (restrict (redirect G V S v) V) p q) : AffineOn S p q := by
  have old := redirected_old m
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [s.size]; decide)
  have sz : (S.erase i).card = 4 := by rw [card_erase_of_mem hi,s.size]
  obtain ⟨M,f⟩ := interpolation s.hp sz
  have e := opposite s.hp sz.ge (f q) (i := v)
    (fun j hj => s.redirected_edge m (mem_erase.mp hj).2)
  have z : first p v i M q = 0 := by
    have a := s.redirected_edge m hi
    rw [sigma,e,polar_flip] at a
    change p v ⬝ᵥ (q i - M q *ᵥ p i) = 0
    rwa [dotProduct_sub,sub_eq_add_neg]
  by_contra na
  have ne := mt (s.affine_test af old).mpr na
  have vanish (r) (mr : Motion (restrict G (V.erase v)) p r) : first p v i M r = 0 := by
    let t := first p v w L r / first p v w L q
    obtain ⟨K,g⟩ := (s.affine_test af (motion_sub old mr t)).mpr
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self])
    have eq := fits_eq s.hp sz.ge (f (r - t • q)) (show Fits _ p (r - t • q) K from
      fun j hj => g _ (mem_erase.mp hj).2)
    have k : first p v i M (r - t • q) = 0 := by
      change p v ⬝ᵥ ((r - t • q) i - M (r - t • q) *ᵥ p i) = 0
      rw [eq,g _ hi,sub_self,dotProduct_zero]
    rwa [map_sub,map_smul,z,smul_zero,sub_zero] at k
  obtain ⟨R,dq,dM,dv,dp,d,dm⟩ := ruleAt s.hp v (residual p i M q) q (M q)
  let r := Function.update dq v 0
  have iv := (mem_erase.mp (s.oldS hi)).1
  have eq := fits_eq s.hp sz.ge (f r) (derivative_fits (f q)
    (fun k => s.out (mem_erase.mp k).2) dp d dm)
  subst dM
  have a : R.vec (q i) (r i) := by simpa [r,iv] using d i
  have db : R.vec (residual p i M q) (residual p i M r) := by
    have u := Rule.mv dm (dp i iv)
    rw [mulVec_zero,zero_add] at u
    exact fun k => R.sub (a k) (u k)
  have h := Rule.eqZero (Rule.dot dv db) z
  have k : p v ⬝ᵥ residual p i M r = 0 := vanish _ (derivative_delete old dp d)
  rw [k,zero_add] at h
  apply na
  refine ⟨M q,fun j hj => ?_⟩
  by_cases ji : j = i
  · subst j; exact sub_eq_zero.mp (Four.dot_self_zero h)
  exact f _ _ (mem_erase.mpr ⟨ji,hj⟩)

end Star
end Rigidity.E3.Bad
