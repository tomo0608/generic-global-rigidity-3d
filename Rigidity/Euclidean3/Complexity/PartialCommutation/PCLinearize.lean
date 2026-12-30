import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCommon
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCTransform

/-! Linearization of finite matrix series by a larger affine pencil.
The evaluation has a nilpotent state transition matrix. Projecting its
kernel to the input coordinates identifies it with the kernel of the
finite series. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ μ α : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] {d : Fin 3 → ℕ}

namespace Linearize
variable (P H : Matrix ι ι ℚ) (V : Matrix ι κ ℚ) (U : Matrix μ ι ℚ) (D : Matrix μ κ ℚ)
    (hp : P * H = 1) (ph : H * P = 1)
include hp ph

lemma kernel_iff (x : ι ⊕ κ → ℚ) :
    (fromBlocks P V (-U) D) *ᵥ x = 0 ↔
      x ∘ Sum.inl = -((H * V) *ᵥ (x ∘ Sum.inr)) ∧
      (D + U * H * V) *ᵥ (x ∘ Sum.inr) = 0 := by
  rw [fromBlocks_mulVec]
  have top : P *ᵥ (x ∘ Sum.inl) + V *ᵥ (x ∘ Sum.inr) = 0 ↔
      x ∘ Sum.inl = -((H * V) *ᵥ (x ∘ Sum.inr)) := by
    rw [add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      have e := congrArg H.mulVec h
      rwa [mulVec_mulVec,ph,one_mulVec,mulVec_neg,mulVec_mulVec] at e
    intro h
    rw [h,mulVec_neg,mulVec_mulVec,← Matrix.mul_assoc,hp,Matrix.one_mul]
  have bottom (h : x ∘ Sum.inl = -((H * V) *ᵥ (x ∘ Sum.inr))) :
      (-U) *ᵥ (x ∘ Sum.inl) + D *ᵥ (x ∘ Sum.inr) =
        (D + U * H * V) *ᵥ (x ∘ Sum.inr) := by
    rw [h,neg_mulVec,mulVec_neg,neg_neg,mulVec_mulVec,← Matrix.mul_assoc,add_mulVec,add_comm]
  constructor
  · intro e
    have t := top.mp (funext fun i => congrFun e (.inl i))
    refine ⟨t,?_⟩
    rw [← bottom t]
    exact funext fun i => congrFun e (.inr i)
  rintro ⟨t,b⟩
  rw [top.mpr t,bottom t,b]
  funext i
  cases i <;> rfl

/-- Elimination with an explicit two-sided inverse, valid for rectangular
output blocks and empty input or state sets. -/
theorem rank :
    (fromBlocks P V (-U) D).rank = Fintype.card ι + (D + U * H * V).rank := by
  let G := (fromBlocks P V (-U) D).mulVecLin
  let R := (D + U * H * V).mulVecLin
  have ker (x : ι ⊕ κ → ℚ) : x ∈ LinearMap.ker G ↔
      x ∘ Sum.inl = -((H * V) *ᵥ (x ∘ Sum.inr)) ∧ x ∘ Sum.inr ∈ LinearMap.ker R :=
    kernel_iff P H V U D hp ph x
  let e : LinearMap.ker G ≃ₗ[ℚ] LinearMap.ker R := {
    toFun := fun x => ⟨x.val ∘ Sum.inr,((ker _).mp x.property).2⟩
    invFun := fun y => ⟨Sum.elim (-((H * V) *ᵥ y.val)) y.val, (ker _).mpr ⟨rfl,y.property⟩⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      cases i with
      | inl i => exact congrFun ((ker _).mp x.property).1.symm i
      | inr i => rfl
    right_inv := by intro y; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have a := G.finrank_range_add_finrank_ker
  have b := R.finrank_range_add_finrank_ker
  rw [e.finrank_eq,finrank_pi,Fintype.card_sum] at a
  rw [finrank_pi] at b
  change finrank ℚ (LinearMap.range G) = Fintype.card ι + finrank ℚ (LinearMap.range R)
  omega

end Linearize

variable (N : System ι ι α) (V : System ι κ α) (U : System μ ι α) (D : System μ κ α)

/-- State, input, output and direct blocks of the linearized system. -/
def System.realize : System (ι ⊕ μ) (ι ⊕ κ) α where
  base := fromBlocks (1 - N.base) V.base (-U.base) D.base
  coeff k i := fromBlocks (-(N.coeff k i)) (V.coeff k i) (-(U.coeff k i)) (D.coeff k i)

variable [Fintype α] (M : Point α d)

omit [Fintype ι] [Fintype κ] in
theorem System.realize_eval :
    ((N.realize V U D).eval M).submatrix (Equiv.sumProdDistrib ι μ (Block.TensorIndex d)).symm
      (Equiv.sumProdDistrib ι κ (Block.TensorIndex d)).symm =
    fromBlocks (1 - N.eval M) (V.eval M) (-(U.eval M)) (D.eval M) := by
  ext (⟨a,x⟩|⟨a,x⟩) (⟨b,y⟩|⟨b,y⟩) <;>
    by_cases h : x = y <;>
    simp [System.realize,System.eval,Matrix.one_apply,h,Finset.sum_neg_distrib] <;> ring

theorem System.realize_rank {t : ℕ} (nil : (N.eval M)^t = 0) :
    ((N.realize V U D).eval M).rank = Fintype.card ι * Block.volume d +
      (D.eval M + U.eval M * (∑ j ∈ range t, (N.eval M)^j) * V.eval M).rank := by
  let H := ∑ j ∈ range t, (N.eval M)^j
  have ph : H * (1 - N.eval M) = 1 := by
    rw [show H = _ from rfl,geom_sum_mul_neg,nil,sub_zero]
  have hp : (1 - N.eval M) * H = 1 := by
    rw [show H = _ from rfl,← neg_sub (N.eval M) 1,Matrix.neg_mul,mul_geom_sum,nil]
    simp
  have eq := Linearize.rank _ _ (V.eval M) (U.eval M) (D.eval M) hp ph
  rw [← N.realize_eval V U D M,Matrix.rank_submatrix,Fintype.card_prod] at eq
  exact eq

private lemma positive_rank_iff {I J : Type} [Fintype J] [Fintype I]
    (A : Matrix I J ℚ) : 0 < A.rank ↔ A ≠ 0 := by
  rw [Nat.pos_iff_ne_zero,ne_eq,rank_eq_finrank_span_cols,Submodule.finrank_eq_zero]
  apply not_congr
  constructor
  · intro h
    ext i j
    have m : A.col j ∈ Submodule.span ℚ (Set.range A.col) := Submodule.subset_span ⟨_,rfl⟩
    rw [h,Submodule.mem_bot] at m
    exact congrFun m i
  rintro rfl
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.zero_mem _

theorem System.realize_gt_iff [Fintype μ] {t : ℕ} (nil : (N.eval M)^t = 0) :
    Fintype.card ι * Block.volume d < ((N.realize V U D).eval M).rank ↔
      D.eval M + U.eval M * (∑ j ∈ range t, (N.eval M)^j) * V.eval M ≠ 0 := by
  rw [N.realize_rank V U D M nil,lt_add_iff_pos_right,positive_rank_iff]

/-- The existence of a nonzero transfer value is equivalent to
a normalized rank test on the linearized pencil. -/
theorem System.realize_pcRank_gt_iff [Fintype μ] {t : ℕ}
    (nil : ∀ d, ∀ M : Point α d, (N.eval M)^t = 0) :
    Fintype.card ι < (N.realize V U D).pcRank ↔
      ∃ d, ∃ M : Point α d,
        D.eval M + U.eval M * (∑ j ∈ range t, (N.eval M)^j) * V.eval M ≠ 0 := by
  rw [System.lt_pcRank]
  exact exists_congr fun d => exists_congr fun M => N.realize_gt_iff V U D M (nil d M)

variable {ν σ : Type}

/-- Select a collection of outputs and inputs of an affine system. -/
def System.select (S : System μ κ α) (f : ν → μ) (g : σ → κ) : System ν σ α where
  base := S.base.submatrix f g
  coeff k i := (S.coeff k i).submatrix f g

omit [Fintype κ] in
theorem System.select_eval (S : System μ κ α) (f : ν → μ) (g : σ → κ) :
    (S.select f g).eval M = (S.eval M).submatrix (Prod.map f id) (Prod.map g id) := by
  rfl

omit [Fintype ι] [Fintype κ] [Fintype α] in
theorem System.realize_select (f : ν → μ) (g : σ → κ) :
    (N.realize V U D).select (Sum.map id f) (Sum.map id g) =
      N.realize (V.select id g) (U.select f id) (D.select f g) := by
  have sub (P : Matrix ι ι ℚ) (Q : Matrix ι κ ℚ) (R : Matrix μ ι ℚ) (T : Matrix μ κ ℚ) :
      (fromBlocks P Q R T).submatrix (Sum.map id f) (Sum.map id g) =
        fromBlocks P (Q.submatrix id g) (R.submatrix f id) (T.submatrix f g) := by
    ext (a|a) (b|b) <;> rfl
  simp only [System.realize, System.select, sub]
  rfl

omit [Fintype κ] in
theorem System.realize_select_rank [Fintype σ] (f : ν → μ) (g : σ → κ)
    {t : ℕ} (nil : (N.eval M)^t = 0) :
    (((N.realize V U D).select (Sum.map id f) (Sum.map id g)).eval M).rank =
      Fintype.card ι * Block.volume d +
      ((D.eval M + U.eval M * (∑ j ∈ range t, (N.eval M)^j) * V.eval M).submatrix
        (Prod.map f id) (Prod.map g id)).rank := by
  rw [System.realize_select, System.realize_rank _ _ _ _ _ nil,
    System.select_eval,System.select_eval,System.select_eval,Matrix.submatrix_add,Pi.add_apply,Pi.add_apply,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

end Rigidity.E3.PC
