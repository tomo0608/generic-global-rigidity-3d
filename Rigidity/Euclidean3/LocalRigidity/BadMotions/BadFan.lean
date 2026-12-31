module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadRatio

@[expose] public section

/-! JT Claim 6.3 and Lemma 6.2 for the degree-five neighbourhood. -/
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

lemma detect (hd : D = nbr G V v \ {a,b})
    (y : Config n 4) (m : Motion (restrict G (V.erase v)) p y)
    (ab : sigma p y a b = 0) (bad : y b ≠ ρ • y a) :
    ∃ c ∈ D, p c ⬝ᵥ (y b - ρ • y a) ≠ 0 := by
  let z := y b - ρ • y a
  by_contra! all
  have ad : a ∉ D := by simp [hd]
  have nz : p a ⬝ᵥ z ≠ 0 := by
    intro h
    apply bad
    apply sub_eq_zero.mp
    apply orthogonal_four s.hp (show 4 ≤ (insert a D).card by rw [card_insert_of_notMem ad,s.dc]) _
    intro i hi
    exact (mem_insert.mp hi).elim (fun e => e.symm ▸ h) (fun k => all _ k)
  have eq : p b ⬝ᵥ z = ρ * (p a ⬝ᵥ z) := by
    simp only [z,dotProduct_sub,dotProduct_smul,smul_eq_mul,m.1 a,m.1 b]
    unfold sigma at ab
    linear_combination -ρ * ab
  let K := vecMulVec (q a) ((p a ⬝ᵥ z)⁻¹ • z)
  have f : Fits (nbr G V v) p q K := by
    intro i hi
    rw [show K = vecMulVec (q a) _ from rfl,Five.outer_apply,smul_dotProduct,
      smul_eq_mul,dotProduct_comm z]
    by_cases ia : i = a
    · rw [ia,inv_mul_cancel₀ nz,one_smul]
    by_cases ib : i = b
    · rw [ib,eq,mul_left_comm,inv_mul_cancel₀ nz,mul_one,s.eq]
    have id : i ∈ D := by rw [hd]; exact mem_sdiff.mpr ⟨hi,by simp [ia,ib]⟩
    rw [s.pq _ id,show p i ⬝ᵥ z = 0 from all _ id,mul_zero,zero_smul]
  have k := fits_eq s.hp s.four.ge (s.fit q) (show Fits _ p q K from
    fun i hi => f _ (mem_erase.mp hi).2)
  apply s.nz
  change q w - L q *ᵥ p w = 0
  rw [k,← f _ s.hw,sub_self]

lemma vanish (c : Fin n) : ∃ r, Fiber F G (V.erase v) S p D r ∧ r a ≠ 0 ∧
    r b = ρ • r a ∧ p c ⬝ᵥ r a = 0 := by
  obtain ⟨d,md,vd,rat⟩ := s.direction
  by_cases h : p c ⬝ᵥ q a = 0
  · exact ⟨q,s.base,s.act,s.eq,h⟩
  let t := p c ⬝ᵥ d a / (p c ⬝ᵥ q a)
  have mr := md.sub s.base t
  refine ⟨_,mr,?_,rat _ mr,?_⟩
  · intro k
    have e := congrArg (fun x => p v ⬝ᵥ x) k
    exact vd (by simpa [dotProduct_sub,dotProduct_smul,s.perp] using e)
  rw [Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    div_mul_cancel₀ _ h,sub_self]

lemma impossible (ha : a ∈ nbr G V v) (hb : b ∈ nbr G V v) (ne : a ≠ b)
    (hd : D = nbr G V v \ {a,b}) (nz : ρ ≠ 0) : False := by
  let W := V.erase v
  let Y := nbr G V v
  let K := SimpleGraph.fromRel (fun i j => i ∈ D ∧ j ∈ D)
  let H := addPair (G ⊔ K) a b
  have inside : G ≤ H := le_trans le_sup_left le_sup_left
  have fixed (J : Graph n) (le : H ≤ J) (i) (hi : i ∈ D) (j) (hj : j ∈ D) (d : i ≠ j) :
      FixedPair (motions J W p) p i j := fun r mr =>
    mr.2 i j ⟨s.ds hi,s.ds hj,le (.inl (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨d,.inl ⟨hi,hj⟩⟩)))⟩
  have make (r) (mr : Fiber F G W S p D r) (eq : r b = ρ • r a) :
      Motion (restrict H W) p r := by
    have old : Motion (restrict (G ⊔ K) W) p r := by
      refine ⟨mr.1.1,fun i j e => ?_⟩
      rcases e.2.2 with k|k
      · exact mr.1.2 _ _ ⟨e.1,e.2.1,k⟩
      have ij : i ∈ D ∧ j ∈ D := ((SimpleGraph.fromRel_adj _ _ _).mp k).2.elim id And.symm
      rw [sigma,mr.2.2 i ij.1,mr.2.2 j ij.2]
      simp
    obtain ⟨l,u⟩ := pinned_ab mr.1 nz eq
    have h := motion_addPair old (show sigma p r a b = 0 by rw [sigma,l,u,add_zero])
    exact ⟨h.1,fun i j e => h.2 _ _ (e.2.2.imp (fun k => ⟨e.1,e.2.1,k⟩) id)⟩
  have small := s.minimal _ (card_erase_lt_of_mem s.hv)
  obtain ⟨y,my,py,bad⟩ : ∃ y, Motion (restrict H W) p y ∧ Pinned D y ∧ y b ≠ ρ • y a := by
    by_contra! all
    apply small H Y
    refine ⟨nbr_subset,s.degreeFive,.inr ⟨a,ha,b,hb,ne,?_⟩⟩
    dsimp only
    rw [← hd]
    exact ⟨fixed H le_rfl,⟨ρ,nz,all⟩,q,make q s.base s.eq,s.pq,s.act⟩
  have ym : Motion (restrict G W) p y :=
    ⟨my.1,fun i j e => my.2 i j ⟨e.1,e.2.1,inside e.2.2⟩⟩
  have ab : sigma p y a b = 0 :=
    my.2 _ _ ⟨s.ha,s.hb,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl ⟨rfl,rfl⟩⟩)⟩
  obtain ⟨c,hc,det⟩ := s.detect hd y ym ab bad
  obtain ⟨r,mr,nr,eq,zero⟩ := s.vanish c
  let J := addPair (addPair H c a) c b
  have sub : H ≤ J := le_trans le_sup_left le_sup_left
  have mj : Motion (restrict J W) p r := by
    have h := make _ mr eq
    have ca : sigma p r c a = 0 := by rw [sigma,zero,mr.2.2 _ hc,dotProduct_zero,add_zero]
    have cb : sigma p r c b = 0 := by
      rw [sigma,eq,dotProduct_smul,zero,smul_zero,mr.2.2 _ hc,dotProduct_zero,add_zero]
    have g := motion_addPair (motion_addPair h ca) cb
    exact ⟨g.1,fun i j e => g.2 _ _ (e.2.2.imp
      (fun k => k.imp (fun l => ⟨e.1,e.2.1,l⟩) id) id)⟩
  apply small J Y
  refine ⟨nbr_subset,s.degreeFive,.inr ⟨a,ha,b,hb,ne,?_⟩⟩
  dsimp only
  rw [← hd]
  refine ⟨fixed J sub,⟨ρ,nz,?_⟩,r,mj,mr.2.2,nr⟩
  intro t mt pt
  have mg : Motion (restrict G W) p t :=
    ⟨mt.1,fun i j e => mt.2 _ _ ⟨e.1,e.2.1,sub (inside e.2.2)⟩⟩
  obtain ⟨k,h⟩ := s.rank_one ym py bad mg pt
  have o := hc
  rw [hd] at o
  have da : c ≠ a := fun e => (mem_sdiff.mp o).2 (by simp [e])
  have db : c ≠ b := fun e => (mem_sdiff.mp o).2 (by simp [e])
  have ca := mt.2 _ _ ⟨s.ds hc,s.ha,.inl (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨da,.inl ⟨rfl,rfl⟩⟩))⟩
  have cb := mt.2 _ _ ⟨s.ds hc,s.hb,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨db,.inl ⟨rfl,rfl⟩⟩)⟩
  simp only [sigma,pt _ hc,dotProduct_zero,add_zero] at ca cb
  have z : p c ⬝ᵥ (t b - ρ • t a) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,ca,cb,smul_zero,sub_zero]
  rw [h,dotProduct_smul,smul_eq_mul] at z
  exact sub_eq_zero.mp (by rw [h,(mul_eq_zero.mp z).resolve_right det,zero_smul])

end Fan
end Rigidity.E3.Bad
