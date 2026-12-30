import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockScalar

/-! Rational matrices have the same rank after extension to the reals.
The Gram determinant detects precisely the independent column families. -/
noncomputable section
open Matrix Module
open scoped Classical
namespace Rigidity.E3.Block

private theorem rational_gram {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℚ) :
    (Aᵀ * A).det ≠ 0 ↔ Function.Injective A.mulVec := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Aᵀ * A).mulVecLin ↔ Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot,← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_transpose_mul_self]

private theorem rational_columns {ι κ α : Type} [Fintype ι] [Fintype α]
    (A : Matrix ι κ ℚ) (f : α → κ) :
    LinearIndependent ℝ ((A.map (algebraMap ℚ ℝ)).col ∘ f) ↔
      LinearIndependent ℚ (A.col ∘ f) := by
  let B := A.submatrix id f
  let φ := algebraMap ℚ ℝ
  change LinearIndependent ℝ (B.map φ).col ↔ LinearIndependent ℚ B.col
  rw [← Matrix.mulVec_injective_iff,← Matrix.mulVec_injective_iff,← Four.gram_inj,← rational_gram]
  have comm : φ (Bᵀ * B).det = ((B.map φ)ᵀ * B.map φ).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map]
  rw [← comm,← map_zero φ,Ne,φ.injective.eq_iff]

theorem rational_rank {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) :
    (A.map (algebraMap ℚ ℝ)).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨α,f,inj,sp,ind⟩ := exists_linearIndependent' ℝ (A.map (algebraMap ℚ ℝ)).col
    letI : Fintype α := Fintype.ofInjective f inj
    have li := (rational_columns A f).mp ind
    rw [Matrix.rank_eq_finrank_span_cols,← sp,finrank_span_eq_card ind,← finrank_span_eq_card li,
      Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
  obtain ⟨α,f,inj,sp,ind⟩ := exists_linearIndependent' ℚ A.col
  letI : Fintype α := Fintype.ofInjective f inj
  have li := (rational_columns A f).mpr ind
  rw [Matrix.rank_eq_finrank_span_cols,← sp,finrank_span_eq_card ind,← finrank_span_eq_card li,
    Matrix.rank_eq_finrank_span_cols]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

end Rigidity.E3.Block
