import Rigidity.Euclidean3.Complexity.Matrices.PolyPivotRows

/-! The explicit row and column orders are permutations. Their common
leading block is a nonsingular minor of the full rank. -/
noncomputable section
open Matrix Module
namespace Rigidity.E3.Poly
variable (r c : ℕ) (B : Table)

def pivotRowEquiv : Equiv.Perm (Fin r) := PivotOrder.perm r (PivotOrder.prefix_stair B c)

def pivotColEquiv : Equiv.Perm (Fin c) :=
  pivotRowEquiv c (prefixRank B c r) (pivotTranspose r c B)

@[simp] theorem pivotRowEquiv_val (i : Fin r) :
    (pivotRowEquiv r c B i).val = orderedPivotRow r c B i.val := rfl

@[simp] theorem pivotColEquiv_val (j : Fin c) :
    (pivotColEquiv r c B j).val = orderedPivotCol r c B j.val := rfl

theorem orderedPivotRow_lt {i : ℕ} (hi : i < r) : orderedPivotRow r c B i < r :=
  (pivotRowEquiv r c B ⟨i,hi⟩).isLt

theorem orderedPivotCol_lt {j : ℕ} (hj : j < c) : orderedPivotCol r c B j < c :=
  (pivotColEquiv r c B ⟨j,hj⟩).isLt

theorem selected_rank :
    (toMatrix (prefixRank B c r) c (fun i j => B (orderedPivotRow r c B i) j)).rank =
      prefixRank B c r := by
  apply le_antisymm
  · exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _)
  have h := Submodule.finrank_mono (PivotOrder.selected_span B c r r le_rfl)
  rw [PivotOrder.dim,PivotOrder.dim,prefixRank_eq (fun i j => B (orderedPivotRow r c B i) j)] at h
  exact h

theorem pivotTranspose_rank :
    prefixRank (pivotTranspose r c B) (prefixRank B c r) c = prefixRank B c r := by
  rw [prefixRank_eq (pivotTranspose r c B)]
  rw [← Matrix.rank_transpose]
  exact selected_rank r c B

def pivotTable : Table := fun i j => B (orderedPivotRow r c B i) (orderedPivotCol r c B j)

theorem pivotTable_eq :
    toMatrix r c (pivotTable r c B) =
      (toMatrix r c B).submatrix (pivotRowEquiv r c B) (pivotColEquiv r c B) := rfl

theorem pivot_det :
    (toMatrix (toMatrix r c B).rank (toMatrix r c B).rank (pivotTable r c B)).det ≠ 0 := by
  rw [← prefixRank_eq B c r]
  apply PC.PivotSearch.square_det
  rw [← Matrix.rank_transpose]
  have h := selected_rank c (prefixRank B c r) (pivotTranspose r c B)
  rw [pivotTranspose_rank] at h
  exact h

def pivotRowOrder : PC.PivotRows (toMatrix r c B) ≃ Fin r :=
  finSumFinEquiv.trans ((finCongr (by
    have h := (toMatrix r c B).rank_le_card_height
    rw [Nat.add_sub_of_le h,Fintype.card_fin])).trans (pivotRowEquiv r c B))

def pivotColOrder : PC.PivotCols (toMatrix r c B) ≃ Fin c :=
  finSumFinEquiv.trans ((finCongr (by
    have h := (toMatrix r c B).rank_le_card_width
    rw [Nat.add_sub_of_le h,Fintype.card_fin])).trans (pivotColEquiv r c B))

theorem pivotMinor_ne :
    ((toMatrix r c B).submatrix (pivotRowOrder r c B) (pivotColOrder r c B)).toBlocks₁₁.det ≠ 0 :=
  pivot_det r c B

end Rigidity.E3.Poly
