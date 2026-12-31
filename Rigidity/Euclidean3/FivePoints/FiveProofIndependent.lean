module

public import Rigidity.Euclidean3.FivePoints.FiveProofAdjacent

@[expose] public section

/-! Differentiate the mixed test in each centre. The resulting identity
on the two four-sets forces ten generic zeros of a nonzero quadric. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V B : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {L M : Config n 4 →ₗ[ℝ] Mat4}

lemma mixed_comm (p : Config n 4) (i j : Fin n) (L M : Config n 4 →ₗ[ℝ] Mat4) (q) :
    mixed p i j L M q = mixed p j i M L q := add_comm _ _

lemma rule_three (hp : AlgebraicGeneric p) (v : Fin n) (a : Point 4)
    (q : Config n 4) (A B C : Mat4) :
    ∃ R : Rule, ∃ dq : Config n 4, ∃ dA dB dC : Mat4,
      R.mat A dA ∧ R.mat B dB ∧ R.mat C dC ∧
      R.vec (p v) a ∧ (∀ i, i ≠ v → R.vec (p i) 0) ∧ ∀ i, R.vec (q i) (dq i) := by
  let y : (Fin n × Fin 4) ⊕ (Fin 3 × Fin 4 × Fin 4) → ℝ :=
    Sum.elim (flat q) (fun e => ![A,B,C] e.1 e.2.1 e.2.2)
  let w := fun i : Fin n × Fin 4 => if i.1 = v then a i.2 else 0
  obtain ⟨R,u,h⟩ := Rule.direction hp w y
  choose d e using h
  let dq : Config n 4 := fun i k => d (.inl (i,k))
  let t : Fin 3 → Mat4 := fun l => .of fun i k => d (.inr (l,i,k))
  exact ⟨R,dq,t 0,t 1,t 2,fun i k => e (.inr (0,i,k)),fun i k => e (.inr (1,i,k)),
    fun i k => e (.inr (2,i,k)),fun k => by simpa [flat,w] using u (v,k),
    fun i ne k => by simpa [flat,w,ne] using u (i,k),fun i k => e (.inl (i,k))⟩

namespace Star
variable (s : Star G V S p v w L) (u : Star G V S p w v M)
include s u

lemma mixed_next (jv : j ≠ v)
    (h : ∀ r, Motion (restrict G ((V.erase v).erase w)) p r → AffineOn S p r →
      mixed p v j L M r = 0)
    (m : Motion (restrict G ((V.erase v).erase w)) p q) (af : AffineOn S p q) (i : Fin n) :
    mixed p i j L M q = 0 := by
  have z := h q m af
  obtain ⟨A,f⟩ := af
  obtain ⟨R,dq,dL,dM,dA,a,b,c,dv,dp,d⟩ := rule_three s.hp v (p i) q (L q) (M q) A
  let r := Function.update dq v 0
  have mr : Motion (restrict G ((V.erase v).erase w)) p r := by
    rw [erase_right_comm] at m ⊢
    exact derivative_delete m dp d
  have ar : AffineOn S p r := ⟨dA,derivative_fits f s.out dp d c⟩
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

lemma cross_fixed (jt : Source.jt44) (m : Motion (restrict G V) p q)
    (hi : i ∈ (nbr G V w).erase v) (hj : j ∈ (nbr G V v).erase w) :
    sigma p q i j = 0 := by
  have h (r) (mr : Motion (restrict G ((V.erase w).erase v)) p r) (af : AffineOn S p r) :
      mixed p w i M L r = 0 := by
    rw [erase_right_comm] at mr
    rw [mixed_comm]
    exact s.mixed_next u s.ne (fun _ => s.mixed_zero u jt) mr af i
  have x := u.mixed_next s (mem_erase.mp (nbr_subset (mem_erase.mp hi).2)).1 h
    (restrict_motion (restrict_motion m w) v) (s.aff.1 _ m) j
  rw [sigma,s.fit q j hj,u.fit q i hi,add_comm]
  exact x

omit u in
lemma disjoint_stars (jt : Source.jt44) : Disjoint (nbr G V v) (nbr G V w) := by
  exact disjoint_left.mpr fun _ a b =>
    s.open_neighbourhood jt s.hp s.hv ⟨s.out,s.degreeFive⟩ s.hw a (mem_filter.mp b).2

lemma incompatible (jt : Source.jt44) : False := by
  obtain ⟨q,m,nt⟩ := s.aff.2
  have opp (i) (hi : i ∈ (nbr G V w).erase v) : q i = -((L q)ᵀ *ᵥ p i) :=
    opposite s.hp s.four.ge (s.fit q) (fun _ hj => s.cross_fixed u jt m hi hj)
  have eq : M q = -(L q)ᵀ := by
    refine fits_eq s.hp u.four.ge (u.fit q) ?_
    intro i hi
    rw [opp i hi,neg_mulVec]
  have sz : 10 ≤ (nbr G V v ∪ nbr G V w).card := by
    rw [card_union_of_disjoint (s.disjoint_stars jt),s.degreeFive,u.degreeFive]
  have sk : (L q)ᵀ = -L q := by
    have hp := s.hp
    obtain ⟨x,a,hx,nz,e⟩ := normalized_generic hp
    apply ten_skew hx nz sz
    rw [← e]
    intro i hi
    have k := m.1 i
    rcases mem_union.mp hi with g|g
    · rw [s.fitted jt m i g] at k
      exact k
    rw [u.fitted jt m i g,eq,neg_mulVec,polar_flip,neg_eq_zero] at k
    exact k
  exact s.four_active m nt ⟨L q,sk,s.fit q⟩

end Star

theorem Minimal.independent (jt : Source.jt44) (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hv : v ∈ V) (five : Five G V S v)
    (hw : w ∈ nbr G V v) : ¬ Five G V S w := by
  intro other
  obtain ⟨L,f⟩ := interpolation hp (show ((nbr G V v).erase w).card = 4 by
    rw [card_erase_of_mem hw,five.2])
  have k : v ∈ nbr G V w := mem_filter.mpr ⟨hv,(mem_filter.mp hw).2.symm⟩
  obtain ⟨M,g⟩ := interpolation hp (show ((nbr G V w).erase v).card = 4 by
    rw [card_erase_of_mem k,other.2])
  have s : Star G V S p v w L := ⟨c,hp,hv,five.1,five.2,hw,f⟩
  exact s.incompatible (M := M) ⟨c,hp,(mem_filter.mp hw).1,other.1,other.2,k,g⟩ jt

end Rigidity.E3.FiveProof
