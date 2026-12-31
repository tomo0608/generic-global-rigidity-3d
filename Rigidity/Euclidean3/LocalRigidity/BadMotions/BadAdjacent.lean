module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadOverlap
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadReduction
public import Rigidity.Euclidean3.FivePoints.FiveProofIndependent

@[expose] public section

/-! JT Lemma 6.7. Two independent variations eliminate the mixed
extension test. The argument also covers intersecting neighbourhoods. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star
variable {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Star
variable (s : Star F G V S p v w L) (u : Star F G V S p w v M)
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
    Pass F S p q := by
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
  exact u.marked.restore u.out (s.marked.restore s.out (s.marked.holds _ x))

lemma axis  :
    ∃ r, Motion (restrict G ((V.erase v).erase w)) p r ∧ Pass F S p r ∧
      second p v L r ≠ 0 ∧ second p w M r = 0 ∧ mixed p v w L M r = 0 := by
  obtain ⟨q,m,nt⟩ := s.toCounter.nontrivial s.hp
  obtain ⟨_,r,h,z,nz⟩ := s.transverse m nt
  refine ⟨r,restrict_motion h.motion _,h.aff,nz,?_,?_⟩
  · have t := h.motion.1 w
    rw [u.old_motion h.motion,polar_flip,neg_eq_zero] at t
    exact t
  change p v ⬝ᵥ (r w - L r *ᵥ p w) = 0 at z
  rw [dotProduct_sub,u.old_motion h.motion,polar_flip] at z
  change p v ⬝ᵥ L r *ᵥ p w + p w ⬝ᵥ M r *ᵥ p v = 0
  linarith

lemma mixed_zero  (m : Motion (restrict G ((V.erase v).erase w)) p q)
    (af : Pass F S p q) : mixed p v w L M q = 0 := by
  by_contra bad
  obtain ⟨r,mr,ar,a,b,c⟩ := s.axis u
  obtain ⟨t,mt,at',d,e,f⟩ := u.axis s
  rw [erase_right_comm] at mt
  have f' : mixed p v w L M t = 0 := (add_comm _ _).trans f
  obtain ⟨k,mk,no⟩ := s.marked.deleted s.hv s.out (H := G) le_rfl (fun _ h => restrict_motion h v)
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
  exact no (pass_back (pass_back (pass_back
    (s.double_extend u mz firstZero secondZero lastZero) at') ar) af)

lemma mixed_next (jv : j ≠ v)
    (h : ∀ r, Motion (restrict G ((V.erase v).erase w)) p r → Pass F S p r →
      mixed p v j L M r = 0)
    (m : Motion (restrict G ((V.erase v).erase w)) p q) (af : Pass F S p q) (i : Fin n) :
    mixed p i j L M q = 0 := by
  have z := h q m af
  obtain ⟨A,f⟩ := af
  obtain ⟨R,dq,dL,dM,dA,a,b,c,dv,dp,d⟩ := rule_three s.hp v (p i) q (L q) (M q) A
  let r := Function.update dq v 0
  have mr : Motion (restrict G ((V.erase v).erase w)) p r := by
    rw [erase_right_comm] at m ⊢
    exact derivative_delete m dp d
  have ar : Pass F S p r := s.marked.diff s.out f dp d c
  have e : L r = dL := fits_eq s.hp s.four.ge (s.fit r)
    (derivative_fits (s.fit q) (fun k => notMem_erase _ _ (nbr_subset (mem_erase.mp k).2)) dp d a)
  have g : M r = dM := fits_eq s.hp u.four.ge (u.fit r)
    (derivative_fits (u.fit q) (notMem_erase _ _) dp d b)
  subst dL dM
  have t := Rule.eqZero (R.add (Rule.dot dv (Rule.mv a (dp j jv)))
    (Rule.dot (dp j jv) (Rule.mv b dv))) z
  have y := h r mr ar
  simp only [mixed,LinearMap.coe_mk,AddHom.coe_mk] at y ⊢
  simp only [mulVec_zero,zero_add,zero_dotProduct,add_zero,dotProduct_add] at t
  linarith

lemma cross_fixed  (m : Motion (restrict G V) p q)
    (hi : i ∈ (nbr G V w).erase v) (hj : j ∈ (nbr G V v).erase w) :
    sigma p q i j = 0 := by
  have h (r) (mr : Motion (restrict G ((V.erase w).erase v)) p r) (af : Pass F S p r) :
      mixed p w i M L r = 0 := by
    rw [erase_right_comm] at mr
    rw [mixed_comm]
    exact s.mixed_next u s.ne (fun _ => s.mixed_zero u) mr af i
  have x := u.mixed_next s (mem_erase.mp (nbr_subset (mem_erase.mp hi).2)).1 h
    (restrict_motion (restrict_motion m w) v) (s.marked.holds _ m) j
  rw [sigma,s.fit q j hj,u.fit q i hi,add_comm]
  exact x

lemma incompatible : False := by
  obtain ⟨q,m,nt⟩ := s.toCounter.nontrivial s.hp
  have opp (i) (hi : i ∈ (nbr G V w).erase v) : q i = -((L q)ᵀ *ᵥ p i) :=
    opposite s.hp s.four.ge (s.fit q) (fun _ hj => s.cross_fixed u m hi hj)
  have eq : M q = -(L q)ᵀ := by
    refine fits_eq s.hp u.four.ge (u.fit q) ?_
    intro i hi
    rw [opp i hi,neg_mulVec]

  have sk : (L q)ᵀ = -L q := by
    apply opposite_skew s.hp s.degreeFive u.degreeFive
    · intro i hi
      have k := m.1 i
      rcases mem_union.mp hi with g|g
      · rw [s.fitted m i g] at k
        exact k
      rw [u.fitted m i g,eq,neg_mulVec,polar_flip,neg_eq_zero] at k
      exact k
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    have t := (s.fitted m _ a).symm.trans (u.fitted m _ b)
    rw [eq,neg_mulVec] at t
    rw [polar,add_mulVec,t,neg_add_cancel]
  exact s.four_active m nt ⟨L q,sk,s.fit q⟩

end Star

theorem Minimal.independent (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hv : v ∈ V) (five : Five G V S v)
    (hw : w ∈ nbr G V v) : ¬ Five G V S w := by
  intro other
  obtain ⟨F,mark⟩ := c.mark hp
  obtain ⟨L,f⟩ := interpolation hp (show ((nbr G V v).erase w).card = 4 by
    rw [card_erase_of_mem hw,five.2])
  have k : v ∈ nbr G V w := mem_filter.mpr ⟨hv,(mem_filter.mp hw).2.symm⟩
  obtain ⟨M,g⟩ := interpolation hp (show ((nbr G V w).erase v).card = 4 by
    rw [card_erase_of_mem k,other.2])
  have s : Star F G V S p v w L := ⟨c,mark,hp,hv,five.1,five.2,hw,f⟩
  exact s.incompatible (M := M) ⟨c,mark,hp,(mem_filter.mp hw).1,other.1,other.2,k,g⟩


theorem no_one (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4)
   (hp : AlgebraicGeneric p) (c : Minimal G V S p) : ¬ CaseOne G V S := by
  rintro ⟨i,hi,f,j,hj,k⟩
  exact c.independent hp hi f hj k

end Rigidity.E3.Bad
