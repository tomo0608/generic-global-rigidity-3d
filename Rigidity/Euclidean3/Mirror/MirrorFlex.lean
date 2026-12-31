module

public import Rigidity.Euclidean3.Mirror.MirrorPin

@[expose] public section

/-! Existence of a nonzero pinned flex. A changed distance row gives
the prescribed rates at the centre. Its zero entries allow a whole
tetrahedron to be pinned by subtracting a skew motion. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r : Config n 4}

lemma skew_fit (hy : AlgebraicGeneric y) (size : 4 ≤ A.card)
    (eq : ∀ i ∈ A, ∀ j ∈ A, sigma y r i j = 0) : TrivialOn A y r := by
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq size
  obtain ⟨T,fit⟩ := interpolation hy sz
  let K := T r
  have other (i) (hi : i ∈ A) : r i = -(Kᵀ *ᵥ y i) :=
    opposite hy sz.ge (fit r) (fun j hj => eq i hi j (sub hj))
  have z : K + Kᵀ = 0 := by
    ext i j
    have h : (fun k => (K+Kᵀ) i k) = 0 := by
      apply orthogonal_four hy sz.ge
      intro l hl
      rw [dotProduct_comm]
      change ((K+Kᵀ) *ᵥ y l) i = 0
      rw [add_mulVec,← show r l = K *ᵥ y l from fit r l hl,other l (sub hl),neg_add_cancel]
      rfl
    exact congrFun h j
  have sk : Kᵀ = -K := eq_neg_of_add_eq_zero_right z
  refine ⟨K,sk,fun i hi => ?_⟩
  rw [other i hi,sk,neg_mulVec,neg_neg]

lemma remove_skew (hy : AlgebraicGeneric y) (sz : 4 ≤ A.card)
    (m : Motion G y r) (eq : ∀ i ∈ A, ∀ j ∈ A, sigma y r i j = 0) :
    ∃ t, Motion G y t ∧ Pinned A t ∧ ∀ i j, sigma y t i j = sigma y r i j := by
  obtain ⟨K,sk,fit⟩ := skew_fit hy sz eq
  let t : Config n 4 := fun i => r i - K *ᵥ y i
  have same (i j) : sigma y t i j = sigma y r i j := by
    simp only [sigma,t,dotProduct_sub]
    linear_combination -(skew_pair sk (y i) (y j))
  refine ⟨t,⟨fun i => ?_,fun i j e => (same i j).trans (m.2 i j e)⟩,
    fun i hi => sub_eq_zero.mpr (fit i hi),same⟩
  simp [t,dotProduct_sub,skew_diag sk,m.1 i]

lemma preserved (s : Step G V v) (w : Witness G V v p q)
    {i j : Fin n} (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v)
    (eq : sq (p i) (p j) = sq (q i) (q j))
    (x) (m : FixedAt G (V.erase v) p x) : vel p x i j = 0 := by
  have ord (i j) (a : i ∈ nbr G V v) (b : j ∈ nbr G V v)
      (h : sq (p i) (p j) = sq (q i) (q j)) (lt : i < j) : vel p x i j = 0 := by
    apply (closed_iff w.1 (nbr_subset a) (nbr_subset b) lt.ne).mp _ x m
    by_contra out
    have bad := witness_missing s w (show (i,j) ∈ missing G (V.erase v) (nbr G V v) from
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,lt⟩,out⟩)
    exact (mem_filter.mp bad).2 h
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact ord i j hi hj eq lt
  · simp [vel]
  rw [vel_comm]
  exact ord j i hj hi ((sq_symm _ _).trans (eq.trans (sq_symm _ _))) lt

namespace Aligned
variable (h : Aligned G V v p q L A a)
include h

lemma active (hv : v ∈ V) : ∃ j ∈ A, sq (q j) (q a) ≠ sq (p j) (p a) := by
  by_contra! all
  apply h.moved a h.left
  apply anchors h.witness.1 h.basis_size
  intro j hj
  rw [sq_symm,sq_symm (p a),← h.fix j hj]
  rcases mem_insert.mp hj with rfl|mj
  · have d := mem_filter.mp (h.lsub h.left)
    have e : sq (p j) (p a) = sq (q j) (q a) := h.witness.2.1 _ _ ⟨hv,d⟩
    rw [h.fix _ (mem_insert_self _ _)] at e ⊢
    exact e.symm
  rw [all _ mj,h.fix j (mem_insert_of_mem mj)]

lemma pinned_flex (s : Step G V v) :
    ∃ r, Motion (restrict G (V.erase v)) (point p) r ∧ Pinned A r ∧ r a ≠ 0 := by
  obtain ⟨j,hj,ne⟩ := h.active s.1
  let S := insert v A
  let W := nbr G V v
  obtain ⟨⟨x,m⟩,e⟩ := Star.delta_mem h.witness s.1 ⟨j,h.asub hj⟩
  have mx := mem_row_ker.mp m
  have val (i) (hi : i ∈ W) : vel p x i v = sq (q i) (q j) - sq (p i) (p j) := congrFun e ⟨i,hi⟩
  have zero (i) (hi : i ∈ A) : vel p x i v = 0 := by
    rw [val i (h.asub hi),h.fix i (mem_insert_of_mem hi),h.fix j (mem_insert_of_mem hj),sub_self]
  have fix (i) (hi : i ∈ S) (k) (hk : k ∈ S) : vel p x i k = 0 := by
    rcases mem_insert.mp hi with rfl|mi <;> rcases mem_insert.mp hk with rfl|mk
    · simp [vel]
    · rw [vel_comm]; exact zero _ mk
    · exact zero _ mi
    exact preserved s h.witness (h.asub mi) (h.asub mk)
      (by rw [h.fix i (mem_insert_of_mem mi),h.fix k (mem_insert_of_mem mk)]) _ mx
  obtain ⟨c,hy,nc⟩ := generic_scale h.witness.1
  obtain ⟨t,mt,pt,rate⟩ := remove_skew hy h.basis_size (lift_motion c mx) (by
    intro i hi k hk
    rw [hom_sigma,fix i hi k hk,mul_zero])
  obtain ⟨u,mu,rfl⟩ := motion_lift nc mt
  refine ⟨liftVel p u 1,by rw [point_eq]; exact lift_motion 1 mu,?_,?_⟩
  · intro i hi
    have z := (smul_eq_zero.mp (pt i (mem_insert_of_mem hi))).resolve_left (nc i)
    exact by rw [liftVel,z,smul_zero]
  intro bad
  have va : liftVel p u c a = 0 := by
    have z := (smul_eq_zero.mp bad).resolve_left (show (1 : Fin n → ℝ) a ≠ 0 from one_ne_zero)
    rw [liftVel,z,smul_zero]
  have k := rate a v
  rw [hom_sigma p x,sigma,va,pt v (mem_insert_self _ _),dotProduct_zero,dotProduct_zero,
    add_zero,val a (h.lsub h.left),sq_symm (q a),sq_symm (p a)] at k
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (nc a) (nc v))) (sub_ne_zero.mpr ne) k.symm

end Aligned
end Rigidity.E3.Mirror
