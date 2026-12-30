import Rigidity.Euclidean3.Complexity.Pencils.PolyNormalizeDefs

/-! Relate the flat-table operations to the two-by-two block matrices
used by exact normalization. The leading block may have order zero. -/
open Matrix Finset
namespace Rigidity.E3.Poly

def blockView (n p q : ℕ) (U : Table) : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin q) ℚ :=
  .of fun i j => U (sumVal i) (sumVal j)

namespace Normalize
variable {n p q s t : ℕ} (T : Table)

lemma blockView_mul (size : n+s = t) (U V : Table) :
    blockView n p q (matMul t U V) = blockView n p s U * blockView n s q V := by
  subst t
  ext i j
  rw [blockView,of_apply,matMul,← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
  symm
  apply Fintype.sum_equiv finSumFinEquiv
  rintro (k|k) <;> rfl

lemma blockView_left (h : (toMatrix n n T).det ≠ 0) :
    blockView n p p (leftTable n T) = PC.PivotBlock.left (blockView n p q T) := by
  have inv (i j : Fin n) :
      inverseTable n T i j = (blockView n p q T).toBlocks₁₁⁻¹ i j :=
    inverseTable_apply T h i j
  ext (i|i) (j|j)
  · simp only [blockView,leftTable,of_apply,sumVal_inl,if_pos i.isLt,if_pos j.isLt,
      PC.PivotBlock.left,fromBlocks_apply₁₁]
    exact inv i j
  · simp [blockView,leftTable,PC.PivotBlock.left]
  · simp only [blockView,leftTable,of_apply,sumVal_inr,sumVal_inl,
      if_neg (Nat.not_lt_of_le (Nat.le_add_right n i.val)),if_pos j.isLt,
      PC.PivotBlock.left,fromBlocks_apply₂₁,Matrix.neg_apply,matMul,
      ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [inv]
    rfl
  · simp [blockView,leftTable,PC.PivotBlock.left,delta,Matrix.one_apply,Fin.val_inj]

lemma blockView_right (h : (toMatrix n n T).det ≠ 0) :
    blockView n q q (rightTable n T) = PC.PivotBlock.right (blockView n p q T) := by
  have inv (i j : Fin n) :
      inverseTable n T i j = (blockView n p q T).toBlocks₁₁⁻¹ i j :=
    inverseTable_apply T h i j
  ext (i|i) (j|j)
  · simp [blockView,rightTable,PC.PivotBlock.right,delta,Matrix.one_apply,Fin.val_inj]
  · simp only [blockView,rightTable,of_apply,sumVal_inl,sumVal_inr,if_pos i.isLt,
      if_neg (Nat.not_lt_of_le (Nat.le_add_right n j.val)),PC.PivotBlock.right,
      fromBlocks_apply₁₂,Matrix.neg_apply,matMul,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [inv]
    rfl
  · simp [blockView,rightTable,PC.PivotBlock.right]
  · simp [blockView,rightTable,PC.PivotBlock.right,delta,Matrix.one_apply,Fin.val_inj]

end Normalize
end Rigidity.E3.Poly
