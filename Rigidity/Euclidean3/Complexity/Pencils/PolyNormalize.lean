import Rigidity.Euclidean3.Complexity.Pencils.PolyNormalizeSystem

/-! Flattening the normalized system back to tables preserves the
rank returned by the uniform tensor evaluation routine. -/
noncomputable section
open Matrix Finset
namespace Rigidity.E3.Poly

def sumEquiv {n p r : ℕ} (e : n+p = r) : Fin n ⊕ Fin p ≃ Fin r :=
  finSumFinEquiv.trans (finCongr e)

@[simp] lemma sumEquiv_val {n p r : ℕ} (e : n+p = r) (i : Fin n ⊕ Fin p) :
    (sumEquiv e i).val = sumVal i := by cases i <;> rfl

variable (r c a : ℕ) (B : Table) (A : Triple)

def normalRows : PC.PivotRows (toMatrix r c B) ≃ Fin r :=
  sumEquiv ((Nat.add_sub_of_le (toMatrix r c B).rank_le_card_height).trans (Fintype.card_fin _))

def normalCols : PC.PivotCols (toMatrix r c B) ≃ Fin c :=
  sumEquiv ((Nat.add_sub_of_le (toMatrix r c B).rank_le_card_width).trans (Fintype.card_fin _))

theorem normalize_eval {d : TensorDims} (M : PC.Point (Fin a) d) :
    ((tableSystem r c a (normalizeCoeff r c B B) (normalizeTriple r c B A)).eval M).submatrix
      (Equiv.prodCongr (normalRows r c B) (Equiv.refl _))
      (Equiv.prodCongr (normalCols r c B) (Equiv.refl _)) =
        (normalizedSystem r c a B A).eval M := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [submatrix_apply,PC.System.eval,of_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    tableSystem,toMatrix,normalRows,normalCols,sumEquiv_val]
  have base : normalizeCoeff r c B B (sumVal i) (sumVal j) =
      (normalizedSystem r c a B A).base i j := normalizeCoeff_eq r c B B i j
  simp only [base,normalizedSystem_coeff r c a B A]

theorem normalizeScore (d : TensorDims) (M : Triple) :
    tensorScore r c a d (normalizeCoeff r c B B) (normalizeTriple r c B A) M =
      tensorScore r c a d B A M := by
  rw [tensorScore_eq (tableSystem r c a (normalizeCoeff r c B B) (normalizeTriple r c B A))
    (tablePoint a d M) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl),
    tensorScore_eq (tableSystem r c a B A) (tablePoint a d M) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl),
    ← normalizedSystem_rank r c a B A, ← normalize_eval, Matrix.rank_submatrix]

end Rigidity.E3.Poly
