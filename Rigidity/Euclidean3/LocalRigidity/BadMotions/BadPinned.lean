module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadAffine

@[expose] public section

/-! JT Lemma 5.9 for the pinned type. Vary a marked vertex and lift
the derivative from its deletion. Pinning two points and one cross term
kills every residual rotation. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}

lemma Minimal.endpoint (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (ha : a ∈ S) (ad : a ∉ D) (ne : a ≠ b)
    (m : Motion (restrict G V) p q) (pq : Pinned D q) (nz : q b ≠ 0)
    (all : ∀ r, Motion (restrict G V) p r → Pinned D r → p a ⬝ᵥ r b = 0) :
    4 ≤ (nbr G V a).card := by
  by_contra! small
  obtain ⟨R,dq,dA,dv,dp,d,_⟩ := ruleAt hp a (q b) q 0
  obtain ⟨x,h⟩ := lift_small hp c.big (c.sub ha) (by omega)
    (derivative_delete (restrict_motion m a) dp d)
  have pin' : Pinned D (Function.update (Function.update dq a 0) a x) := by
    intro i hi
    have ei : i ≠ a := fun e => ad (e ▸ hi)
    simpa [ei] using Rule.vecEq (d i) (show R.vec 0 0 from fun _ => R.zero) (pq i hi)
  have zero := all _ h pin'
  simp only [Function.update_of_ne ne.symm] at zero
  have z := Rule.eqZero (Rule.dot dv (d b)) (all q m pq)
  rw [zero,zero_add] at z
  exact nz (Four.dot_self_zero z)

lemma two_pins (hp : AlgebraicGeneric p) (sz : D.card = 2) (ad : a ∉ D) (bd : b ∉ D)
    (ne : a ≠ b) (sk : Aᵀ = -A) (pins : ∀ i ∈ D, A *ᵥ p i = 0)
    (cross : p b ⬝ᵥ A *ᵥ p a = 0) : ∀ i, A *ᵥ p i = 0 := by
  have ac : (insert a D).card = 3 := by simp [ad,sz]
  apply skew_pinned sk hp ac
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  · apply orthogonal_four hp (show 4 ≤ (insert b (insert i D)).card by simp [ne.symm,bd,ac]) _
    intro j hj
    rcases mem_insert.mp hj with rfl|k
    · exact cross
    rcases mem_insert.mp k with rfl|l
    · exact skew_diag sk _
    have z := skew_pair sk (p j) (p i)
    rwa [pins j l,dotProduct_zero,add_zero] at z
  exact pins _ h

lemma perp_three (hp : AlgebraicGeneric p) (sz : D.card = 3) (ad : a ∉ D) :
    ∃ x, x ≠ (0 : Point 4) ∧ ∀ i ∈ D, p i ⬝ᵥ x = 0 := by
  have ac : (insert a D).card = 4 := by simp [ad,sz]
  let e := (equivFinOfCardEq ac).symm
  let f : Fin 4 → Fin n := fun i => (e i).val
  have u := pointRows_unit hp f (fun _ _ h => e.injective (Subtype.ext h))
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr u (fun i => if f i = a then 1 else 0)
  have k (i) (hi : i ∈ insert a D) : p i ⬝ᵥ x = if i = a then 1 else 0 := by
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    rw [← show f j = i from congrArg Subtype.val hj]
    exact congrFun hx j
  refine ⟨x,fun z => ?_,fun i hi => ?_⟩
  · simpa [z] using k a (mem_insert_self _ _)
  simpa [show i ≠ a from fun e => ad (e ▸ hi)] using k i (mem_insert_of_mem hi)

lemma Minimal.replace_triangle (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (hv : v ∈ V) (small : (nbr G V v).card ≤ 3)
    (ha : a ∈ V.erase v) (hb : b ∈ V.erase v) (ne : a ≠ b)
    (dc : D.card = 3) (ds : D ⊆ V.erase v) (ad : a ∉ D) (bd : b ∉ D)
    (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) (pq : Pinned D q)
    {ρ : ℝ} (nz : ρ ≠ 0) (ratio : q b = ρ • q a) (act : q a ≠ 0) : False := by
  let T := insert a (insert b D)
  have data (r) (mr : Motion (restrict G (V.erase v)) p r) :
      ∃ t : ℝ, TrivialOn (V.erase v) p (r - t • q) := by
    obtain ⟨x,h⟩ := lift_small hp c.big hv small mr
    obtain ⟨t,K,sk,f⟩ := c.unimotion hp m nt h
    refine ⟨t,K,sk,fun i hi => ?_⟩
    simpa only [Pi.sub_apply,Function.update_of_ne (mem_erase.mp hi).1]
      using f _ (mem_erase.mp hi).2
  have eq : T \ {a,b} = D := by
    ext i
    by_cases ia : i = a
    · simp [ia,ad,T]
    by_cases ib : i = b
    · simp [ib,bd,T]
    simp [T,ia,ib]
  apply c.minimal _ (card_erase_lt_of_mem hv) G T
  refine ⟨insert_subset ha (insert_subset hb ds),by simp [T,ad,bd,ne,dc],
    .inr ⟨a,by simp [T],b,by simp [T],ne,?_⟩⟩
  dsimp only
  rw [eq]
  refine ⟨?_,⟨ρ,nz,?_⟩,q,restrict_motion m _,pq,act⟩
  · intro i hi j hj _ r mr
    obtain ⟨t,K,sk,f⟩ := data r mr
    have l := f i (ds hi)
    have k := f j (ds hj)
    simp only [Pi.sub_apply,Pi.smul_apply,pq _ hi,pq _ hj,smul_zero,sub_zero] at l k
    rw [sigma,l,k]
    exact skew_pair sk _ _
  intro r mr pr
  obtain ⟨t,K,sk,f⟩ := data r mr
  have pins (i) (hi : i ∈ D) : K *ᵥ p i = 0 := by
    rw [← f i (ds hi),Pi.sub_apply,Pi.smul_apply,pq i hi,pr i hi,smul_zero,sub_zero]
  have z := skew_pinned sk hp dc pins
  have e (i) (hi : i ∈ V.erase v) : r i = t • q i := sub_eq_zero.mp ((f i hi).trans (z i))
  rw [e _ ha,e _ hb,ratio,smul_comm]

end Rigidity.E3.Bad
