module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadCommute

@[expose] public section

/-! Motions of the deletion that are trivial on S. If they are all
trivial on the neighbourhood, the restriction to S must be affine. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star

def Frozen (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) (v : Fin n) :=
  ∀ r, Motion (restrict G (V.erase v)) p r → TrivialOn S p r → TrivialOn (nbr G V v) p r

namespace Star
variable (s : Star F G V S p v w L)
include s

lemma oldS : S ⊆ V.erase v := fun _ hi =>
  mem_erase.mpr ⟨fun e => s.out (e ▸ hi),s.sub hi⟩

lemma zero_second (tr : TrivialOn (nbr G V v) p r) : second p v L r = 0 := by
  obtain ⟨K,sk,f⟩ := tr
  have e := fits_eq s.hp s.four.ge (s.fit r) (show Fits _ p r K from fun _ hi =>
    f _ (mem_erase.mp hi).2)
  change quadratic (L r) (p v) = 0
  rw [e]
  exact skew_diag sk _

lemma ratio (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) (hd : D = S \ {a,b})
    (m : Motion (restrict G V) p q) (pq : Pinned D q) (act : q a ≠ 0)
    (nz : ρ ≠ 0) (rat : ∀ t, Motion (restrict G V) p t → Pinned D t → t b = ρ • t a) :
    ∀ r, Motion (restrict G (V.erase v)) p r → first p v w L r = 0 → Pinned D r →
      r b = ρ • r a := by
  have ds : D ⊆ S := hd.symm ▸ sdiff_subset
  have dc : D.card = 3 := by rw [hd]; exact triple s.size ha hb ne
  have nt : ¬ TrivialOn S p q := by
    rintro ⟨K,sk,f⟩
    exact act ((f a ha).trans (skew_pinned sk s.hp dc
      (fun i hi => (f _ (ds hi)).symm.trans (pq _ hi)) _))
  obtain ⟨R,d,h,z,n⟩ := s.transverse m nt
  have av := (mem_erase.mp (s.oldS ha)).1
  have bv := (mem_erase.mp (s.oldS hb)).1
  have pd : Pinned D d := fun i hi => Rule.vecEq (h.rate _ (mem_erase.mp (s.oldS (ds hi))).1)
    (show R.vec 0 0 from fun _ => R.zero) (pq _ hi)
  have cross : p b ⬝ᵥ d a = 0 := by
    simpa using Rule.eqZero (Rule.dot (h.diff b bv) (h.rate a av))
      (pinned_ab m nz (rat _ m pq)).1
  have all (t) (mt : Motion (restrict G (V.erase v)) p t)
      (at' : AffineOn (nbr G V v) p t) (pt : Pinned D t) : p b ⬝ᵥ t a = 0 := by
    have k := (s.transfer_ker mt).mp ((s.transfer_equiv mt).mpr at')
    let u := second p v L t / second p v L d
    have x := s.extend_both (motion_sub h.motion mt u)
      (by rw [map_sub,map_smul,k,z,smul_zero,sub_zero])
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self])
    have e := (pinned_ab x nz (rat _ x (fun i hi => by
      simp [(mem_erase.mp (s.oldS (ds hi))).1,pd i hi,pt i hi]))).1
    simpa [av,dotProduct_sub,dotProduct_smul,cross] using e
  intro r mr k pr
  exact aff_ratio_test s.hp (restrict_motion m v) ⟨_,s.fitted m⟩ pq act (rat _ m pq) all
    mr ((s.transfer_equiv mr).mp ((s.transfer_ker mr).mpr k)) pr

lemma detect (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) (hd : D = S \ {a,b})
    (pq : Pinned D q) (rat : q b = ρ • q a) (na : ¬ AffineOn S p q)
    (y : Config n 4) (m : Motion (restrict G (V.erase v)) p y)
    (ab : sigma p y a b = 0) (bad : y b ≠ ρ • y a) :
    ∃ c ∈ D, p c ⬝ᵥ (y b - ρ • y a) ≠ 0 := by
  let z := y b - ρ • y a
  by_contra! all
  have ad : a ∉ D := by simp [hd]
  have dc : D.card = 3 := by rw [hd]; exact triple s.size ha hb ne
  have nz : p a ⬝ᵥ z ≠ 0 := by
    intro h
    apply bad
    apply sub_eq_zero.mp
    apply orthogonal_four s.hp (show 4 ≤ (insert a D).card by rw [card_insert_of_notMem ad,dc]) _
    intro i hi
    exact (mem_insert.mp hi).elim (fun e => e.symm ▸ h) (fun k => all _ k)
  have eq : p b ⬝ᵥ z = ρ * (p a ⬝ᵥ z) := by
    simp only [z,dotProduct_sub,dotProduct_smul,smul_eq_mul,m.1 a,m.1 b]
    unfold sigma at ab
    linear_combination -ρ * ab
  apply na
  refine ⟨vecMulVec (q a) ((p a ⬝ᵥ z)⁻¹ • z),fun i hi => ?_⟩
  rw [Five.outer_apply,smul_dotProduct,smul_eq_mul,dotProduct_comm z]
  by_cases ia : i = a
  · rw [ia,inv_mul_cancel₀ nz,one_smul]
  by_cases ib : i = b
  · rw [ib,eq,mul_left_comm,inv_mul_cancel₀ nz,mul_one,rat]
  have id : i ∈ D := by rw [hd]; exact mem_sdiff.mpr ⟨hi,by simp [ia,ib]⟩
  rw [pq _ id,show p i ⬝ᵥ z = 0 from all _ id,mul_zero,zero_smul]

lemma select (fr : Frozen G V S p v) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (hd : D = S \ {a,b}) (m : Motion (restrict G V) p q) (pq : Pinned D q)
    (act : q a ≠ 0) (nz : ρ ≠ 0)
    (rat : ∀ t, Motion (restrict G V) p t → Pinned D t → t b = ρ • t a) (c : Fin n) :
    ∃ r, Motion (restrict G (V.erase v)) p r ∧ Pinned D r ∧ r a ≠ 0 ∧
      r b = ρ • r a ∧ p c ⬝ᵥ r a = 0 := by
  by_cases zero : p c ⬝ᵥ q a = 0
  · exact ⟨q,restrict_motion m _,pq,act,rat _ m pq,zero⟩
  have ds : D ⊆ S := hd.symm ▸ sdiff_subset
  have dc : D.card = 3 := by rw [hd]; exact triple s.size ha hb ne
  have nt : ¬ TrivialOn S p q := by
    rintro ⟨K,sk,f⟩
    exact act ((f a ha).trans (skew_pinned sk s.hp dc
      (fun i hi => (f _ (ds hi)).symm.trans (pq _ hi)) _))
  obtain ⟨R,d,h,z,n⟩ := s.transverse m nt
  have pd : Pinned D d := fun i hi => Rule.vecEq (h.rate _ (mem_erase.mp (s.oldS (ds hi))).1)
    (show R.vec 0 0 from fun _ => R.zero) (pq _ hi)
  let t := p c ⬝ᵥ d a / (p c ⬝ᵥ q a)
  let r := d - t • q
  have mr := motion_sub (restrict_motion m v) h.motion t
  have pr : Pinned D r := fun i hi => by simp [r,pd _ hi,pq _ hi]
  have k : first p v w L r = 0 := by
    rw [show r = d - t • q from rfl,map_sub,map_smul,z,(s.zero_tests m).1,smul_zero,sub_zero]
  have eq : r b = ρ • r a := s.ratio ha hb ne hd m pq act nz rat _ mr k pr
  refine ⟨r,mr,pr,?_,eq,?_⟩
  · intro e
    have tr : TrivialOn S p r := by
      refine ⟨0,by simp,fun i hi => ?_⟩
      rw [zero_mulVec]
      by_cases ia : i = a
      · rwa [ia]
      by_cases ib : i = b
      · rw [ib,eq,e,smul_zero]
      apply pr
      rw [hd]
      exact mem_sdiff.mpr ⟨hi,by simp [ia,ib]⟩
    have l := s.zero_second (fr r mr tr)
    rw [show r = d - t • q from rfl,map_sub,map_smul,(s.zero_tests m).2,smul_zero,sub_zero] at l
    exact n l
  rw [show r = d - t • q from rfl,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    div_mul_cancel₀ _ zero,sub_self]

end Star
end Rigidity.E3.Bad
