import Rigidity.Euclidean3.Complexity.Pencils.PolyNormalizeBlocks

/-! Agreement with the explicit pivot built from the ordered full minor. -/
noncomputable section
open Matrix
namespace Rigidity.E3.Poly
variable (r c : ℕ) (B U : Table)

def tablePivot : PC.Pivot (toMatrix r c B) :=
  PC.pivotOfMinor _ (pivotRowOrder r c B) (pivotColOrder r c B) (pivotMinor_ne r c B)

lemma orderedCoeff_eq :
    blockView (toMatrix r c B).rank (Fintype.card (Fin r) - (toMatrix r c B).rank)
      (Fintype.card (Fin c) - (toMatrix r c B).rank) (orderedCoeff r c B U) =
      (toMatrix r c U).submatrix (pivotRowOrder r c B) (pivotColOrder r c B) := by
  ext (i|i) (j|j) <;> rfl

lemma pivotTable_blocks :
    blockView (toMatrix r c B).rank (Fintype.card (Fin r) - (toMatrix r c B).rank)
      (Fintype.card (Fin c) - (toMatrix r c B).rank) (pivotTable r c B) =
      (toMatrix r c B).submatrix (pivotRowOrder r c B) (pivotColOrder r c B) :=
  orderedCoeff_eq r c B B

theorem normalizeCoeff_blocks :
    blockView (toMatrix r c B).rank (Fintype.card (Fin r) - (toMatrix r c B).rank)
      (Fintype.card (Fin c) - (toMatrix r c B).rank) (normalizeCoeff r c B U) =
      (tablePivot r c B).left * toMatrix r c U * (tablePivot r c B).right := by
  let n := (toMatrix r c B).rank
  let p := Fintype.card (Fin r) - n
  let q := Fintype.card (Fin c) - n
  have er : n+p = r := (Nat.add_sub_of_le (toMatrix r c B).rank_le_card_height).trans
    (Fintype.card_fin r)
  have ec : n+q = c := (Nat.add_sub_of_le (toMatrix r c B).rank_le_card_width).trans
    (Fintype.card_fin c)
  unfold normalizeCoeff
  dsimp only
  rw [prefixRank_eq, Normalize.blockView_mul ec, Normalize.blockView_mul er,
    Normalize.blockView_left (q := q) _ (pivot_det r c B),
    Normalize.blockView_right (p := p) _ (pivot_det r c B),
    orderedCoeff_eq, pivotTable_blocks]
  exact (PC.PivotBlock.reindex_normal (toMatrix r c U) (pivotRowOrder r c B)
    (pivotColOrder r c B) (PC.PivotBlock.left ((toMatrix r c B).submatrix
      (pivotRowOrder r c B) (pivotColOrder r c B)))
      (PC.PivotBlock.right ((toMatrix r c B).submatrix
        (pivotRowOrder r c B) (pivotColOrder r c B)))).symm

theorem normalizeCoeff_eq (i : PC.PivotRows (toMatrix r c B)) (j : PC.PivotCols (toMatrix r c B)) :
    normalizeCoeff r c B U (sumVal i) (sumVal j) =
      ((tablePivot r c B).left * toMatrix r c U * (tablePivot r c B).right) i j :=
  congrArg (fun X => X i j) (normalizeCoeff_blocks r c B U)

theorem normalizeBase_eq :
    blockView (toMatrix r c B).rank (Fintype.card (Fin r) - (toMatrix r c B).rank)
      (Fintype.card (Fin c) - (toMatrix r c B).rank) (normalizeCoeff r c B B) =
      fromBlocks 1 0 0 0 :=
  (normalizeCoeff_blocks r c B B).trans (tablePivot r c B).normal

end Rigidity.E3.Poly
