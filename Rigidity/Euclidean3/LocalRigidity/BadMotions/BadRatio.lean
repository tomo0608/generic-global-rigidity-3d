module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadRate

@[expose] public section

/-! A nonaffine five-star would induce a smaller pinned counterexample.
The map r ↦ r(b) − ρ r(a) has rank at most one on pinned motions
of the deletion. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star

namespace Fan
variable (s : Fan F G V S p v w L D a b q ρ)
include s

lemma constant (mr : Fiber F G (V.erase v) S p D r)
    (vr : p v ⬝ᵥ r a = -(q a ⬝ᵥ q a)) {t : ℝ}
    (kr : r b = ρ • r a + t • q a) : t = 0 := by
  have nz : p v ⬝ᵥ r a ≠ 0 := by
    rw [vr,neg_ne_zero]
    exact fun e => s.act (Four.dot_self_zero e)
  obtain ⟨A,f⟩ := s.base.2.1
  obtain ⟨M,g⟩ := mr.2.1
  obtain ⟨R,dq,dr,dA,dM,du,dt,dv,dp,d,h,da,dm,u,k⟩ := joint s.hp v (q a) q r A M ρ t
  have mq' := s.diff s.base f dp d da
  have mr' := s.diff mr g dp h dm
  obtain ⟨z,e⟩ := s.tangent dv d u
  have l := s.delta mr nz kr mq'
  rw [← vr] at z
  rw [z,div_self nz,one_mul] at l
  have eq : du = t := smul_left_injective ℝ s.act (add_left_cancel (e.symm.trans l))
  subst du
  have dratio := s.delta mr nz kr mr'
  have diff : dr b = (ρ • dr a + t • r a) + (t • dq a + dt • q a) :=
    Rule.vecEq (h b) (show R.vec (ρ • r a + t • q a)
      ((ρ • dr a + t • r a) + (t • dq a + dt • q a)) from
      fun i => R.add (R.mul u (h a i)) (R.mul k (d a i))) kr
  simp only [Function.update_of_ne (mem_erase.mp s.ha).1,
    Function.update_of_ne (mem_erase.mp s.hb).1] at dratio z
  have test := congrArg (fun x => p v ⬝ᵥ x) (diff.symm.trans dratio)
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,s.perp,mul_zero,add_zero,z] at test
  exact (mul_eq_zero.mp (show t * (p v ⬝ᵥ r a) = 0 by linarith)).resolve_right nz

lemma direction :
    ∃ r, Fiber F G (V.erase v) S p D r ∧ p v ⬝ᵥ r a ≠ 0 ∧
      ∀ z, Fiber F G (V.erase v) S p D z → z b = ρ • z a := by
  obtain ⟨A,f⟩ := s.base.2.1
  obtain ⟨R,dq,_,dA,_,du,_,dv,dp,d,_,da,_,u,_⟩ := joint s.hp v (q a) q q A A ρ ρ
  have mr := s.diff s.base f dp d da
  obtain ⟨z,e⟩ := s.tangent dv d u
  have nz : p v ⬝ᵥ (Function.update dq v 0) a ≠ 0 := by
    rw [z,neg_ne_zero]
    exact fun e => s.act (Four.dot_self_zero e)
  refine ⟨_,mr,nz,fun y my => ?_⟩
  simpa only [s.constant mr z e,mul_zero,zero_smul,add_zero] using s.delta mr nz e my

lemma key (mr : Motion (restrict G (V.erase v)) p r) (pr : Pinned D r)
    (z : first p v w L r = 0) (h : second p v L r = 0) : r b = ρ • r a := by
  have k := s.marked.restore s.out (s.marked.holds _ (s.extend_both mr z h))
  obtain ⟨_,_,_,u⟩ := s.direction
  exact u _ ⟨mr,k,pr⟩

lemma rank_one {y : Config n 4} (my : Motion (restrict G (V.erase v)) p y) (py : Pinned D y)
    (ny : y b ≠ ρ • y a)
    (mr : Motion (restrict G (V.erase v)) p r) (pr : Pinned D r) :
    ∃ k : ℝ, r b - ρ • r a = k • (y b - ρ • y a) := by
  obtain ⟨d,md,vd,u⟩ := s.direction
  have nz : first p v w L d ≠ 0 := by
    intro e
    obtain ⟨k,h⟩ := s.scale md e
    exact vd (by rw [h a s.ha,dotProduct_smul,s.perp,smul_zero])
  have pin (x z : Config n 4) (px : Pinned D x) (pz : Pinned D z) (k : ℝ) :
      Pinned D (x - k • z) := fun i hi => by simp [px i hi,pz i hi]
  let test := fun x => second p v L x - first p v w L x / first p v w L d * second p v L d
  have test_zero (x) (mx : Motion (restrict G (V.erase v)) p x) (px : Pinned D x)
      (h : test x = 0) : x b = ρ • x a := by
    let k := first p v w L x / first p v w L d
    have t := s.key (motion_sub md.1 mx k) (pin _ _ px md.2.2 _)
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
      (by rw [map_sub,map_smul,smul_eq_mul]; exact h)
    rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,u d md,smul_sub,smul_comm k ρ] at t
    exact sub_left_injective t
  have bad : test y ≠ 0 := fun z => ny (test_zero y my py z)
  let k := test r / test y
  have z : test (r - k • y) = 0 := by
    have t : k * test y = test r := div_mul_cancel₀ _ bad
    unfold test at t ⊢
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rw [sub_div,mul_div_assoc]
    linear_combination -t
  have e := test_zero _ (motion_sub my mr k) (pin _ _ pr py _) z
  rw [Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_sub,smul_comm ρ k] at e
  refine ⟨k,?_⟩
  rw [smul_sub,sub_eq_iff_eq_add.mp e]
  abel

end Fan
end Rigidity.E3.Bad
