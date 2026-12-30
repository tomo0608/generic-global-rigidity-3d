import Rigidity.Euclidean3.Complexity.Pencils.PolyNormalizeCoeff
import Rigidity.Euclidean3.Complexity.Tensors.PolySplitIndex
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCTransform

/-! Simultaneous normalization of all three coefficient families.
The explicit pivot leaves every evaluated rank, and hence the partially
commutative rank, unchanged. -/
open Matrix
namespace Rigidity.E3.Poly
variable {m : ℕ}

def normalizeTriple (r c : ℕ) (B : Table) (A : Triple) : Triple :=
  fun k l => normalizeCoeff r c B (A k l)

theorem computes_normalizeTriple {r c : Args m → ℕ} {B : Args m → Table}
    {A : Args m → Triple} (hr : ComputesNat r) (hc : ComputesNat c)
    (hb : ComputesTable B) (ha : ComputesTriple A) :
    ComputesTriple (fun x => normalizeTriple (r x) (c x) (B x) (A x)) := by
  intro k
  exact computes_normalizeCoeff hr.weaken hc.weaken hb.weaken
    (U := fun z : Args (m+1) => A (Fin.tail z) k (z 0).length) (ha k)

noncomputable section
variable (r c a : ℕ) (B : Table) (A : Triple)

def normalizedSystem :
    PC.System (PC.PivotRows (toMatrix r c B)) (PC.PivotCols (toMatrix r c B)) (Fin a) :=
  (tableSystem r c a B A).transform (tablePivot r c B).left (tablePivot r c B).right

theorem normalizedSystem_base : (normalizedSystem r c a B A).base = fromBlocks 1 0 0 0 :=
  (tablePivot r c B).normal

theorem normalizedSystem_coeff (k : Fin 3) (l : Fin a)
    (i : PC.PivotRows (toMatrix r c B)) (j : PC.PivotCols (toMatrix r c B)) :
    normalizeTriple r c B A k l (sumVal i) (sumVal j) =
      (normalizedSystem r c a B A).coeff k l i j :=
  normalizeCoeff_eq r c B (A k l) i j

theorem normalizedSystem_rank {d : TensorDims} (M : PC.Point (Fin a) d) :
    ((normalizedSystem r c a B A).eval M).rank = ((tableSystem r c a B A).eval M).rank :=
  (tableSystem r c a B A).transform_rank _ _ _ _ (tablePivot r c B).inv_mul_left
    (tablePivot r c B).right_mul_inv M

theorem normalizedSystem_pcRank :
    (normalizedSystem r c a B A).pcRank = (tableSystem r c a B A).pcRank := by
  apply le_antisymm
  · rw [PC.System.pcRank_le]
    intro d M
    rw [normalizedSystem_rank]
    exact ((tableSystem r c a B A).pcRank_le (r := (tableSystem r c a B A).pcRank)).mp le_rfl d M
  rw [PC.System.pcRank_le]
  intro d M
  rw [← normalizedSystem_rank]
  exact ((normalizedSystem r c a B A).pcRank_le
    (r := (normalizedSystem r c a B A).pcRank)).mp le_rfl d M

end
end Rigidity.E3.Poly
