module

public import Rigidity.Euclidean3.FivePoints.FiveProofJets

@[expose] public section

/-! Reduction lemma in Section 2. The commutator argument uses arbitrary
real motions and coordinate derivations extended to their entries. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G H : Graph n} {S D : Finset (Fin n)} {p q r : Config n 4}
  {A : Mat4} {a : Point 4} {R : Rule}

def vary (a : Point 4) (r : Config n 4) : Config n 4 :=
  fun i => (a ⬝ᵥ r i) • a

lemma vary_symm (a : Point 4) (r q : Config n 4) (i j : Fin n) :
    vary a r i ⬝ᵥ q j = vary a q j ⬝ᵥ r i := by
  simp [vary,smul_dotProduct,mul_comm]

lemma vary_rule (hp : AlgebraicGeneric p) (a : Point 4) (r q : Config n 4) (A : Mat4) :
    ∃ R : Rule, ∃ dq : Config n 4, ∃ dA : Mat4,
      (∀ i, R.vec (p i) (vary a r i)) ∧ (∀ i, R.vec (q i) (dq i)) ∧ R.mat A dA := by
  let z : (Fin n × Fin 4) ⊕ (Fin 4 × Fin 4) → ℝ :=
    Sum.elim (flat q) (fun e => A e.1 e.2)
  obtain ⟨R,f,h⟩ := Rule.direction hp (flat (vary a r)) z
  choose d e using h
  exact ⟨R,fun i k => d (.inl (i,k)),.of fun i k => d (.inr (i,k)),
    fun i k => f (i,k),fun i k => e (.inl (i,k)),fun i k => e (.inr (i,k))⟩

lemma bracket (hp : AlgebraicGeneric p) (mq : Motion G p q) (mr : Motion G p r)
    (pin : Pinned S r) (fit : Fits S p q A) (a : Point 4) :
    ∃ s B, Motion G p s ∧ Fits S p s B ∧
      ∀ i, quadratic A (p i) = 0 →
        quadratic B (p i) + (a ⬝ᵥ r i) * (a ⬝ᵥ (A + Aᵀ) *ᵥ p i) = 0 := by
  obtain ⟨P,dq,B,dp,hq,hB⟩ := vary_rule hp a r q A
  obtain ⟨Q,dr,_,ep,hr,_⟩ := vary_rule hp a q r 0
  refine ⟨dq - dr,B,⟨?_,?_⟩,?_,?_⟩
  · intro i
    have z := Rule.eqZero (Rule.dot (dp i) (hq i)) (mq.1 i)
    have t := Rule.eqZero (Rule.dot (ep i) (hr i)) (mr.1 i)
    rw [vary_symm] at z
    rw [Pi.sub_apply,dotProduct_sub]
    linarith
  · intro i j e
    have z := Rule.eqZero (P.add (Rule.dot (dp i) (hq j)) (Rule.dot (dp j) (hq i))) (mq.2 i j e)
    have t := Rule.eqZero (Q.add (Rule.dot (ep i) (hr j)) (Rule.dot (ep j) (hr i))) (mr.2 i j e)
    rw [vary_symm,vary_symm a r q j i] at z
    simp only [sigma,Pi.sub_apply,dotProduct_sub]
    linarith
  · intro i hi
    have x := Rule.vecEq (hq i) (Rule.mv hB (dp i)) (fit i hi)
    have y : dr i = 0 := Rule.vecEq (hr i) (show Q.vec 0 0 from fun _ => Q.zero) (pin i hi)
    simp [Pi.sub_apply,x,y,vary,pin i hi]
  intro i z
  have h := Rule.eqZero (Rule.dot (dp i) (Rule.mv hB (dp i))) z
  have k : p i ⬝ᵥ A *ᵥ a = a ⬝ᵥ Aᵀ *ᵥ p i := by
    rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_comm]
  simp only [vary,mulVec_smul,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,k] at h
  rw [quadratic,add_mulVec,dotProduct_add]
  linarith

lemma fits_eq (hp : AlgebraicGeneric p) (sz : 4 ≤ S.card) {B : Mat4}
    (f : Fits S p q A) (g : Fits S p q B) : A = B := by
  ext i j
  have z : A i - B i = 0 := orthogonal_four hp sz _ fun k hk => by
    rw [dotProduct_comm,sub_dotProduct]
    exact sub_eq_zero.mpr (congrFun ((f k hk).symm.trans (g k hk)) i)
  exact congrFun (sub_eq_zero.mp z) j

lemma test_zero {v w : Point 4} (nw : w ≠ 0) (h : ∀ a, (a ⬝ᵥ v) * (a ⬝ᵥ w) = 0) :
    v = 0 := by
  have ww : w ⬝ᵥ w ≠ 0 := by simpa using nw
  have wv := (mul_eq_zero.mp (h w)).resolve_right ww
  have vw : v ⬝ᵥ w = 0 := (dotProduct_comm _ _).trans wv
  have z := h (v+w)
  rw [add_dotProduct,add_dotProduct,wv,vw,add_zero,zero_add] at z
  simpa using (mul_eq_zero.mp z).resolve_right ww

lemma moving_pair (jt : Source.jt44) (hp : AlgebraicGeneric p) (sz : S.card = 5)
    (aff : ∀ t, Motion G p t → AffineOn S p t)
    (mq : Motion G p q) (nt : ¬ TrivialOn S p q)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : sigma p q x y ≠ 0 := by
    intro z
    apply nt
    apply affine_fixed_trivial jt hp sz (G := addPair G x y)
      (fun _ m => aff _ ⟨m.1,fun a b e => m.2 a b (.inl e)⟩) hx hy ne
      (fun _ m => m.2 x y (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl ⟨rfl,rfl⟩⟩)))
    exact motion_addPair mq z

lemma pin_common (jt : Source.jt44) (hp : AlgebraicGeneric p) (sz : S.card = 5)
    (aff : ∀ t, Motion G p t → AffineOn S p t)
    (mq : Motion G p q) (nt : ¬ TrivialOn S p q)
    (mr : Motion G p r) (pin : Pinned S r) (fit : Fits S p q A)
    (dis : Disjoint S D) (dc : D.card = 4) (quad : ∀ i ∈ D, quadratic A (p i) = 0) :
    Pinned D r := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have act := moving_pair jt hp sz aff mq nt hx hy ne
  intro i hi
  have nw : (A + Aᵀ) *ᵥ p i ≠ 0 := by
    intro zero
    apply nt
    refine ⟨A,?_,fit⟩
    apply nine_skew hp (Y := S ∪ D) (by rw [card_union_of_disjoint dis,sz,dc])
      (mem_union_left _ hx) (mem_union_right _ hi) (fun eq => disjoint_left.mp dis (eq ▸ hx) hi)
    · intro k hk
      rcases mem_union.mp hk with h|h
      · have z := mq.1 k
        rw [fit _ h] at z
        exact z
      exact quad _ h
    have z := congrArg (fun w => p x ⬝ᵥ w) zero
    rw [add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm (p x) (p i ᵥ* A),
      ← dotProduct_mulVec,dotProduct_zero] at z
    exact z
  apply test_zero nw
  intro a
  obtain ⟨s,B,m,f,d⟩ := bracket hp mq mr pin fit a
  let t := sigma p s x y / sigma p q x y
  have tr : TrivialOn S p (s - t • q) := by
    apply affine_fixed_trivial jt hp sz (G := addPair G x y)
      (fun _ h => aff _ ⟨h.1,fun u v e => h.2 u v (.inl e)⟩) hx hy ne
      (fun _ h => h.2 x y (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl ⟨rfl,rfl⟩⟩)))
    apply motion_addPair (motion_sub mq m t)
    have eq : t * sigma p q x y = sigma p s x y := div_mul_cancel₀ _ act
    simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at eq ⊢
    linarith
  obtain ⟨K,sk,g⟩ := tr
  have eq : B - t • A = K := by
    refine fits_eq hp (by omega : 4 ≤ S.card) ?_ g
    intro j hj
    rw [Pi.sub_apply,Pi.smul_apply,f _ hj,fit _ hj,sub_mulVec,smul_mulVec]
  have k := skew_diag sk (p i)
  rw [← eq,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    show p i ⬝ᵥ A *ᵥ p i = 0 from quad i hi,mul_zero,sub_zero] at k
  simpa only [quadratic,k,zero_add] using d i (quad i hi)

/-- If one motion moves the five-set and fixes the cross pairs,
all motions fix those cross pairs. -/
theorem lift_four (jt : Source.jt44) (hp : AlgebraicGeneric p) (sz : S.card = 5)
    (aff : ∀ t, Motion G p t → AffineOn S p t)
    (mq : Motion G p q) (nt : ¬ TrivialOn S p q)
    (dis : Disjoint S D) (dc : D.card = 4)
    (cross : ∀ i ∈ D, ∀ j ∈ S, sigma p q i j = 0) :
    CommonFour G univ S D := by
  obtain ⟨A,fit⟩ := aff q mq
  have quad (i) (hi : i ∈ D) : quadratic A (p i) = 0 := by
    have z := mq.1 i
    rw [opposite hp (by omega : 4 ≤ S.card) fit (cross i hi),polar_flip,neg_eq_zero] at z
    exact z
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have act := moving_pair jt hp sz aff mq nt hx hy ne
  refine ⟨fun i hi => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dis.symm hi⟩,dc,?_⟩
  intro i hi j hj
  apply (fixed_iff_closed hp (show i ≠ j from fun e => disjoint_left.mp dis.symm hi (e.symm ▸ hj))).mp
  intro s ms
  let t := sigma p s x y / sigma p q x y
  have m := motion_sub mq ms t
  have tr : TrivialOn S p (s - t • q) := by
    by_contra bad
    apply moving_pair jt hp sz aff m bad hx hy ne
    have eq : t * sigma p q x y = sigma p s x y := div_mul_cancel₀ _ act
    simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at eq ⊢
    linarith
  obtain ⟨K,sk,g⟩ := tr
  let k : Config n 4 := fun l => K *ᵥ p l
  have mk : Motion G p k := ⟨fun _ => skew_diag sk _,fun _ _ _ => skew_pair sk _ _⟩
  have pin : Pinned S (s - t • q - (1 : ℝ) • k) := by
    intro l hl
    rw [one_smul,Pi.sub_apply,g _ hl]
    exact sub_self _
  have atD := pin_common jt hp sz aff mq nt (motion_sub mk m 1) pin fit dis dc quad i hi
  rw [one_smul,Pi.sub_apply,sub_eq_zero] at atD
  have z : sigma p (s - t • q) i j = 0 := by
    rw [sigma,atD,g _ hj]
    exact skew_pair sk _ _
  have e := cross i hi j hj
  simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul] at z e ⊢
  linear_combination z + t * e

theorem reduce (jt : Source.jt44) (hp : AlgebraicGeneric p) (sz : S.card = 5)
    (aff : ∀ t, Motion G p t → AffineOn S p t)
    (inc : ∀ t, Motion H p t → Motion G p t)
    (h : AffineNontrivial {q | Motion H p q} S p) (d : CommonFour H univ S D) :
    CommonFour G univ S D := by
  obtain ⟨_,q,m,nt⟩ := h
  apply lift_four jt hp sz aff (inc q m) nt _ d.2.1
  · intro i hi j hj
    have e := d.2.2 i hi j hj
    exact (fixed_iff_closed hp e.1).mpr e q m
  exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (d.1 b)).2 a

end Rigidity.E3.FiveProof
