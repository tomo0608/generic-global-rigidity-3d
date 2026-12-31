module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadRedirectTest

@[expose] public section

/-! A moving marked pair stays moving after the rerouting. Adding the
pair kills the remaining motion. -/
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

lemma rigid_pair (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (miss : ¬ G.Adj i j)
    (m : Motion (restrict G V) p q) (z : sigma p q i j = 0) : TrivialOn V p q := by
  obtain ⟨r,mr,nt⟩ := s.toCounter.nontrivial s.hp
  have k := s.active s.hp mr nt hi hj ne miss
  obtain ⟨t,K,sk,f⟩ := s.unimotion s.hp mr nt m
  have e : sigma p (q - t • r) i j = 0 := by
    rw [sigma,f i (s.sub hi),f j (s.sub hj)]
    exact skew_pair sk _ _
  have u : t * sigma p r i j = 0 := by
    simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at e z ⊢
    linear_combination z - e
  rw [(mul_eq_zero.mp u).resolve_right k,zero_smul,sub_zero] at f
  exact ⟨K,sk,f⟩

lemma old_pair (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (miss : ¬ G.Adj i j)
    (m : Motion (restrict G (V.erase v)) p q) (z : sigma p q i j = 0)
    (k : first p v w L q = 0) (l : second p v L q = 0) : TrivialOn (V.erase v) p q := by
  obtain ⟨K,sk,f⟩ := s.rigid_pair hi hj ne miss (s.extend_both m k l) (by
    simpa [sigma,(mem_erase.mp (s.oldS hi)).1,(mem_erase.mp (s.oldS hj)).1] using z)
  refine ⟨K,sk,fun a ha => ?_⟩
  simpa only [Function.update_of_ne (mem_erase.mp ha).1] using f _ (mem_erase.mp ha).2

lemma redirected_pair (af : BadA (motions G V p) S p)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (miss : ¬ G.Adj i j)
    (m : Motion (restrict (redirect G V S v) V) p q) (z : sigma p q i j = 0) :
    TrivialOn S p q := by
  have old := redirected_old m
  have aq := s.redirected_affine af m
  have k := (s.affine_test af old).mp aq
  obtain ⟨M,f⟩ := aq
  have sz : 4 ≤ S.card := by rw [s.size]; decide
  have op := opposite s.hp sz f (i := v) (fun _ h => s.redirected_edge m h)
  have zero : quadratic M (p v) = 0 := by
    have h := m.1 v
    rwa [op,polar_flip,neg_eq_zero] at h
  by_cases l : second p v L q = 0
  · obtain ⟨K,sk,g⟩ := s.old_pair hi hj ne miss old z k l
    exact ⟨K,sk,fun i hi => g _ (s.oldS hi)⟩
  have diag {r K} (mr : Motion (restrict G (V.erase v)) p r) (g : Fits S p r K)
      (e : sigma p r i j = 0) : quadratic K (p v) = 0 := by
    let t := second p v L r / second p v L q
    have h := motion_sub old mr t
    have d : sigma p (r - t • q) i j = 0 := by
      simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at e z ⊢
      linear_combination e - t * z
    obtain ⟨P,sk,u⟩ := s.old_pair hi hj ne miss h d
      (by rw [map_sub,map_smul,k,smul_zero,sub_zero]; exact (s.affine_test af mr).mp ⟨_,g⟩)
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ l,sub_self])
    have eq : K - t • M = P := by
      apply fits_eq s.hp sz (q := r - t • q) _ (fun a ha => u _ (s.oldS ha))
      intro a ha
      rw [Pi.sub_apply,Pi.smul_apply,g _ ha,f _ ha,sub_mulVec,smul_mulVec]
    have y : quadratic P (p v) = 0 := skew_diag sk _
    rwa [← eq,quad_sub,zero,mul_zero,sub_zero] at y
  have diff {r dr : Config n 4} {R : Rule} (dp : ∀ a, a ≠ v → R.vec (p a) 0)
      (d : ∀ a, R.vec (r a) (dr a)) (e : sigma p r i j = 0) :
      sigma p (Function.update dr v 0) i j = 0 := by
    have iv := (mem_erase.mp (s.oldS hi)).1
    have jv := (mem_erase.mp (s.oldS hj)).1
    simpa [sigma,iv,jv] using Rule.eqZero
      (R.add (Rule.dot (dp _ iv) (d j)) (Rule.dot (dp _ jv) (d i))) e
  have pol {r K} (mr : Motion (restrict G (V.erase v)) p r) (g : Fits S p r K)
      (e : sigma p r i j = 0) : polar K (p v) = 0 := by
    obtain ⟨R,dr,dK,dv,dp,d,dk⟩ := ruleAt s.hp v (polar K (p v)) r K
    have t := diag (derivative_delete mr dp d) (derivative_fits g s.out dp d dk) (diff dp d e)
    have u := diff_quad dk dv (diag mr g e)
    rw [t,zero_add] at u
    exact Four.dot_self_zero u
  refine ⟨M,skew_of_quadratic ?_,f⟩
  intro x
  obtain ⟨R,dq,dM,dv,dp,d,dm⟩ := ruleAt s.hp v x q M
  have t := pol (derivative_delete old dp d) (derivative_fits f s.out dp d dm) (diff dp d z)
  have dQ : R.mat (M + Mᵀ) (dM + dMᵀ) := fun a b => R.add (dm a b) (dm b a)
  have hq := Rule.vecEq (Rule.mv dQ dv) (show R.vec 0 0 from fun _ => R.zero) (pol old f z)
  change polar M x + polar dM (p v) = 0 at hq
  rw [t,add_zero] at hq
  have y := polar_eval M x x
  rw [hq,dotProduct_zero] at y
  unfold quadratic
  linarith

lemma lift_trivial (fr : Frozen G V S p v) (af : BadA (motions G V p) S p)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (miss : ¬ G.Adj i j)
    (m : Motion (restrict (redirect G V S v) V) p q) (tr : TrivialOn S p q) :
    TrivialOn V p q := by
  have old := redirected_old m
  have z : sigma p q i j = 0 := by
    obtain ⟨K,sk,f⟩ := tr
    rw [sigma,f _ hi,f _ hj]
    exact skew_pair sk _ _
  obtain ⟨K,sk,f⟩ := s.old_pair hi hj ne miss old z
    ((s.affine_test af old).mp (s.redirected_affine af m))
    (s.zero_second (fr _ old tr))
  have e := opposite s.hp (show 4 ≤ S.card by rw [s.size]; decide)
    (show Fits S p q K from fun _ h => f _ (s.oldS h)) (i := v) (fun _ h => s.redirected_edge m h)
  rw [sk,neg_mulVec,neg_neg] at e
  refine ⟨K,sk,fun a ha => ?_⟩
  by_cases av : a = v
  · rwa [av]
  exact f _ (mem_erase.mpr ⟨av,ha⟩)

end Star
end Rigidity.E3.Bad
