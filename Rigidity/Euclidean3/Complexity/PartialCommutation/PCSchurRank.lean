import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! Rank test for a rectangular block matrix with an invertible leading
square block. We keep the determinant as a common denominator. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.PC.Schur
variable {K ι κ μ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem block_rank (P : Matrix ι ι K) (A : Matrix ι κ K) (B : Matrix μ ι K)
    (D : Matrix μ κ K) (hp : P.det ≠ 0) :
    Fintype.card ι < (fromBlocks P A B D).rank ↔
      P.det • D ≠ B * P.adjugate * A := by
  rw [← not_le,ne_eq]
  apply not_congr
  let U := fromRows P B
  let M := fromBlocks P A B D
  constructor
  · intro low
    have inj : Function.Injective U.mulVec := by
      intro x y eq
      simp only [U,fromRows_mulVec] at eq
      apply Matrix.mulVec_injective_of_isUnit (P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp))
      exact funext fun i => congrFun eq (.inl i)
    have size : U.rank = Fintype.card ι := by
      rw [rank_eq_finrank_span_cols,finrank_span_eq_card (Matrix.mulVec_injective_iff.mp inj)]
    have inc : LinearMap.range U.mulVecLin ≤ LinearMap.range M.mulVecLin := by
      rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨.inl i,?_⟩
      funext j; cases j <;> rfl
    have same := Submodule.eq_of_le_of_finrank_le inc (show M.rank ≤ U.rank from low.trans_eq size.symm)
    ext i j
    have mem : M.col (.inr j) ∈ LinearMap.range U.mulVecLin := by
      rw [same,Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨_,rfl⟩
    obtain ⟨x,hx⟩ := mem
    change U *ᵥ x = _ at hx
    rw [show U = fromRows P B by rfl,fromRows_mulVec] at hx
    have left : P *ᵥ x = A.col j := funext fun a => congrFun hx (.inl a)
    have right : B *ᵥ x = D.col j := funext fun a => congrFun hx (.inr a)
    change (P.det • D.col j) i = ((B * P.adjugate) *ᵥ A.col j) i
    rw [← right,← left,mulVec_mulVec,Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_mulVec_assoc]
  intro eq
  let W := P.det⁻¹ • (P.adjugate * A)
  have pw : P * W = A := by
    rw [show W = _ from rfl,Matrix.mul_smul,← Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,
      Matrix.one_mul,inv_smul_smul₀ hp]
  have bw : B * W = D := by
    rw [show W = _ from rfl,Matrix.mul_smul,← Matrix.mul_assoc,← eq,inv_smul_smul₀ hp]
  have fac : U * fromCols 1 W = fromBlocks P A B D := by
    rw [show U = _ from rfl,fromRows_mul_fromCols,Matrix.mul_one,Matrix.mul_one,pw,bw]
  rw [← fac]
  exact (rank_mul_le_left _ _).trans U.rank_le_card_width


abbrev P := Polynomial ℚ
abbrev F := RatFunc ℚ
abbrev generic := algebraMap P F

lemma det_bound (M : Matrix ι ι P) (w : ι → ℕ)
    (deg : ∀ i j, (M i j).natDegree ≤ w i) :
    M.det.natDegree ≤ ∑ i, w i := by
  rw [← det_transpose,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have prod : (∏ i, Mᵀ (σ i) i).natDegree ≤ ∑ i, w i :=
    (natDegree_prod_le _ _).trans (sum_le_sum (fun i _ => deg i (σ i)))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using prod

lemma adj_bound (M : Matrix ι ι P) (deg : ∀ i j, (M i j).natDegree ≤ 1) (i j) :
    (M.adjugate i j).natDegree ≤ Fintype.card ι - 1 := by
  rw [adjugate_apply]
  let w := fun a => if a = j then 0 else 1
  refine (det_bound _ w ?_).trans ?_
  · intro a b
    rw [updateRow_apply]
    by_cases e : a = j
    · simp [e,w,Pi.single_apply]; split <;> simp
    simpa [w,e] using deg a b
  rw [← add_sum_erase _ _ (mem_univ j)]
  have e : (∑ i ∈ univ.erase j, w i) = ∑ _i ∈ univ.erase j, (1 : ℕ) :=
    sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
  rw [e]; simp [w]

omit [DecidableEq ι] in
lemma specialize_le (M : Matrix ι κ P) (z : ℚ) :
    (M.map (evalRingHom z)).rank ≤ (M.map generic).rank := by
  obtain ⟨r,c,h⟩ := rank_minor (M.map (evalRingHom z))
  apply minor_le_rank _ (r := r) (c := c)
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det] at h ⊢
  exact fun e => h (by rw [(RatFunc.algebraMap_injective ℚ) (e.trans (map_zero generic).symm),map_zero])

omit [DecidableEq ι] in
lemma grid (M : Matrix ι κ P) (deg : ∀ i j, (M i j).natDegree ≤ 1) :
    ∃ z : ℕ, z ≤ Fintype.card κ ∧ (M.map generic).rank ≤ (M.map (evalRingHom (z:ℚ))).rank := by
  obtain ⟨r,c,h⟩ := rank_minor (M.map generic)
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det] at h
  let p := (M.submatrix r c).det
  have nz : p ≠ 0 := fun e => h (by rw [show (M.submatrix r c).det = 0 from e,map_zero])
  have size : p.natDegree ≤ Fintype.card κ := by
    refine (det_bound (M.submatrix r c) (fun _ => 1) (fun i j => deg _ _)).trans ?_
    simpa using (M.map generic).rank_le_card_width
  let S := (range (Fintype.card κ + 1)).image (Nat.cast : ℕ → ℚ)
  have card : p.natDegree < S.card := by
    unfold S
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
    exact Nat.lt_succ_of_le size
  by_contra! bad
  apply nz
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S _ card
  intro x m
  obtain ⟨k,hk,rfl⟩ := mem_image.mp m
  by_contra ne
  apply not_le.mpr (bad k (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  apply minor_le_rank _ (r := r) (c := c)
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact ne

end Rigidity.E3.PC.Schur
