import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank

/-! Rational elimination with a nonsingular leading block. If the
leading block has full rank, any nonzero entry of the remaining block
would give a strictly larger nonsingular minor. -/
noncomputable section
open Matrix
namespace Rigidity.E3.PC.PivotBlock
variable {r : ℕ} {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix (Fin r ⊕ m) (Fin r ⊕ n) ℚ)

def left : Matrix (Fin r ⊕ m) (Fin r ⊕ m) ℚ :=
  fromBlocks M.toBlocks₁₁⁻¹ 0 (-(M.toBlocks₂₁ * M.toBlocks₁₁⁻¹)) 1

def leftInv : Matrix (Fin r ⊕ m) (Fin r ⊕ m) ℚ :=
  fromBlocks M.toBlocks₁₁ 0 M.toBlocks₂₁ 1

def right : Matrix (Fin r ⊕ n) (Fin r ⊕ n) ℚ :=
  fromBlocks 1 (-(M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)) 0 1

def rightInv : Matrix (Fin r ⊕ n) (Fin r ⊕ n) ℚ :=
  fromBlocks 1 (M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) 0 1

def rest : Matrix m n ℚ :=
  -(M.toBlocks₂₁ * M.toBlocks₁₁⁻¹) * M.toBlocks₁₂ + M.toBlocks₂₂

omit [Fintype n] [DecidableEq n] in
lemma left_mul_inv (h : M.toBlocks₁₁.det ≠ 0) : left M * leftInv M = 1 := by
  simp [left,leftInv,fromBlocks_multiply,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.neg_mul]

omit [Fintype n] [DecidableEq n] in
lemma inv_mul_left (h : M.toBlocks₁₁.det ≠ 0) : leftInv M * left M = 1 := by
  simp [left,leftInv,fromBlocks_multiply,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]

omit [Fintype m] [DecidableEq m] in
lemma right_mul_inv : right M * rightInv M = 1 := by
  simp [right,rightInv,fromBlocks_multiply]

omit [Fintype m] [DecidableEq m] in
lemma inv_mul_right : rightInv M * right M = 1 := by
  simp [right,rightInv,fromBlocks_multiply]

lemma eliminate (h : M.toBlocks₁₁.det ≠ 0) :
    left M * M * right M = fromBlocks 1 0 0 (rest M) := by
  have cut : left M * M = fromBlocks 1 (M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) 0 (rest M) := by
    conv_lhs => rhs; rw [← fromBlocks_toBlocks M]
    simp only [left,fromBlocks_multiply,Matrix.zero_mul,Matrix.one_mul,add_zero,
      Matrix.neg_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
      Matrix.mul_one,neg_add_cancel,rest]
  rw [cut]
  simp [right,fromBlocks_multiply]

omit [DecidableEq m] [DecidableEq n] in
lemma no_extra (W : Matrix m n ℚ)
    (le : (fromBlocks (1 : Matrix (Fin r) (Fin r) ℚ) 0 0 W).rank ≤ r) : W = 0 := by
  ext i j
  change W i j = 0
  by_contra nz
  let A := fromBlocks (1 : Matrix (Fin r) (Fin r) ℚ) 0 0 W
  let row : Fin r ⊕ Unit → Fin r ⊕ m := Sum.map id (fun _ => i)
  let col : Fin r ⊕ Unit → Fin r ⊕ n := Sum.map id (fun _ => j)
  have eq : A.submatrix row col = fromBlocks (1 : Matrix (Fin r) (Fin r) ℚ)
      0 0 (Matrix.of fun _ _ : Unit => W i j) := by
    ext (a|a) (b|b) <;> rfl
  have nd : (A.submatrix row col).det ≠ 0 := by
    rw [eq,det_fromBlocks_zero₂₁,det_one,one_mul,det_unique]
    exact nz
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Fin r ⊕ Unit) = r+1 by simp)).symm
  have more : r + 1 ≤ A.rank := by
    apply minor_le_rank A (r := row ∘ e) (c := col ∘ e)
    rw [← submatrix_submatrix,det_submatrix_equiv_self]
    exact nd
  exact Nat.not_succ_le_self _ (more.trans le)

lemma normal (h : M.toBlocks₁₁.det ≠ 0) (le : M.rank ≤ r) :
    left M * M * right M = fromBlocks 1 0 0 0 := by
  have k := (rank_mul_le_left (left M * M) (right M)).trans
    ((rank_mul_le_right (left M) M).trans le)
  rw [eliminate M h] at k ⊢
  rw [no_extra (rest M) k]

end Rigidity.E3.PC.PivotBlock
