module

public import Rigidity.Euclidean3.FivePoints.FiveProofRigid

@[expose] public section

/-! Triangle pinning and the ratio test in JT Lemma 5.4.
The commutator proof uses derivations in place of rational specialization. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G : Graph n} {V S D : Finset (Fin n)} {p q r : Config n 4}
  {a b v : Fin n} {ρ : ℝ}

lemma pin (hp : AlgebraicGeneric p) (dc : D.card = 3) (av : a ∉ D)
    (fix : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair {q | Motion G p q} p i j)
    (m : Motion G p q) :
    ∃ r, Motion G p r ∧ Pinned D r ∧ ∀ i j, sigma p r i j = sigma p q i j := by
  let X := insert a D
  have sz : X.card = 4 := by simp [X,av,dc]
  let e := (equivFinOfCardEq sz).symm
  let f : Fin 4 → Fin n := fun i => (e i).val
  have u := pointRows_unit hp f (fun _ _ h => e.injective (Subtype.ext h))
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr u
    (fun i => if f i = a then 0 else -(p a ⬝ᵥ q (f i)))
  have k (i) (hi : i ∈ X) : p i ⬝ᵥ x = if i = a then 0 else -(p a ⬝ᵥ q i) := by
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    rw [← show f j = i from congrArg Subtype.val hj]
    exact congrFun hx j
  let t := Function.update q a x
  have vertex : VertexMotion p t := by
    intro i
    by_cases h : i = a
    · subst i; simpa [t] using k a (mem_insert_self _ _)
    simp [t,h,m.1 i]
  have tc (i) (hi : i ∈ D) : t i = q i := Function.update_of_ne (show i ≠ a from fun h => av (h ▸ hi)) _ _
  have edge (i) (hi : i ∈ D) : sigma p t a i = 0 := by
    have eq := k i (mem_insert_of_mem hi)
    rw [if_neg (show i ≠ a from fun h => av (h ▸ hi))] at eq
    rw [sigma,tc i hi,show t a = x from Function.update_self _ _ _,eq,add_neg_cancel]
  obtain ⟨K,sk,h⟩ := trivial_of_fixed hp sz.ge vertex (by
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|l
    · exact edge j ((mem_insert.mp hj).resolve_left ne.symm)
    rcases mem_insert.mp hj with rfl|r'
    · simpa [sigma,add_comm] using edge i l
    rw [sigma,tc i l,tc j r']
    exact fix _ l _ r' ne _ m)
  let z : Config n 4 := fun i => q i - K *ᵥ p i
  have same (i j) : sigma p z i j = sigma p q i j := by
    simp only [sigma,z,dotProduct_sub]
    linarith [skew_pair sk (p i) (p j)]
  refine ⟨z,⟨fun i => by simp [z,dotProduct_sub,m.1 i,skew_diag sk],
    fun i j adj => (same i j).trans (m.2 i j adj)⟩,?_,same⟩
  intro i hi
  exact sub_eq_zero.mpr ((tc i hi).symm.trans (h i (mem_insert_of_mem hi)))

lemma pinned_ab (m : Motion G p q) (nz : ρ ≠ 0) (eq : q b = ρ • q a) :
    p b ⬝ᵥ q a = 0 ∧ p a ⬝ᵥ q b = 0 := by
  have t := m.1 b
  rw [eq,dotProduct_smul,smul_eq_mul] at t
  exact ⟨(mul_eq_zero.mp t).resolve_left nz,by rw [eq,dotProduct_smul,m.1 a,smul_zero]⟩

lemma fix_ab (hp : AlgebraicGeneric p) (dc : D.card = 3) (av : a ∉ D)
    (fix : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair {q | Motion G p q} p i j)
    (nz : ρ ≠ 0) (ratio : ∀ q, Motion G p q → Pinned D q → q b = ρ • q a) :
    FixedPair {q | Motion G p q} p a b := by
  intro q m
  obtain ⟨r,mr,pr,same⟩ := pin hp dc av fix m
  obtain ⟨l,k⟩ := pinned_ab mr nz (ratio r mr pr)
  rw [← same,sigma,l,k,add_zero]

lemma commutator (hp : AlgebraicGeneric p) (mq : Motion G p q) (mr : Motion G p r)
    (pq : Pinned D q) (pr : Pinned D r)
    (all : ∀ t, Motion G p t → Pinned D t → p b ⬝ᵥ t a = 0) (x : Point 4) :
    (x ⬝ᵥ r b) * (x ⬝ᵥ q a) = (x ⬝ᵥ q b) * (x ⬝ᵥ r a) := by
  obtain ⟨P,dq,_,dp,hq,_⟩ := vary_rule hp x r q 0
  obtain ⟨Q,dr,_,ep,hr,_⟩ := vary_rule hp x q r 0
  have ms : Motion G p (dq - dr) := by
    constructor
    · intro i
      have z := Rule.eqZero (Rule.dot (dp i) (hq i)) (mq.1 i)
      have t := Rule.eqZero (Rule.dot (ep i) (hr i)) (mr.1 i)
      rw [vary_symm] at z
      rw [Pi.sub_apply,dotProduct_sub]
      linarith
    intro i j e
    have z := Rule.eqZero (P.add (Rule.dot (dp i) (hq j)) (Rule.dot (dp j) (hq i))) (mq.2 i j e)
    have t := Rule.eqZero (Q.add (Rule.dot (ep i) (hr j)) (Rule.dot (ep j) (hr i))) (mr.2 i j e)
    rw [vary_symm,vary_symm x r q j i] at z
    simp only [sigma,Pi.sub_apply,dotProduct_sub]
    linarith
  have ps : Pinned D (dq - dr) := by
    intro i hi
    rw [Pi.sub_apply,Rule.vecEq (hq i) (show P.vec 0 0 from fun _ => P.zero) (pq i hi),
      Rule.vecEq (hr i) (show Q.vec 0 0 from fun _ => Q.zero) (pr i hi),sub_zero]
  have l := Rule.eqZero (Rule.dot (dp b) (hq a)) (all _ mq pq)
  have k := Rule.eqZero (Rule.dot (ep b) (hr a)) (all _ mr pr)
  have h := all _ ms ps
  simp only [Pi.sub_apply,dotProduct_sub,vary,smul_dotProduct,smul_eq_mul] at l k h
  linarith

lemma ratio_test (hp : AlgebraicGeneric p) (mq : Motion G p q) (pq : Pinned D q)
    (active : q a ≠ 0) (eq : q b = ρ • q a)
    (all : ∀ t, Motion G p t → Pinned D t → p b ⬝ᵥ t a = 0)
    (mr : Motion G p r) (pr : Pinned D r) : r b = ρ • r a := by
  apply sub_eq_zero.mp
  apply test_zero active
  intro x
  have c := commutator hp mq mr pq pr all x
  rw [eq,dotProduct_smul,smul_eq_mul] at c
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linear_combination c

end Rigidity.E3.Bad
