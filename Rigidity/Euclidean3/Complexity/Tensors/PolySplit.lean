import Rigidity.Euclidean3.Complexity.Tensors.PolySplitIndex

/-! A single-class rank computation on the partially evaluated tables
is exactly the rank of the full substitution, for all table contents. -/
noncomputable section
open Matrix
namespace Rigidity.E3.Poly

lemma splitTableBase_eq (r c a : ℕ) (d : TensorDims) (k : Fin 3) (B : Table) (A M : Triple)
    (i : Fin (r * restSize d k)) (j : Fin (c * restSize d k)) :
    splitTableBase d k a B A M i j =
      PC.splitBase (tableSystem r c a B A) (tablePoint a d M) k
        (restRows r d k i) (restRows c d k j) := by
  have mat := tensorTable_eq (B := B) (A := A) (M := Function.update M k 0)
    (tableSystem r c a B A) (tablePoint a (restDims d k) (Function.update M k 0))
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have eq := congrArg (fun X => X i j) mat
  exact eq.trans (restEval r c a d k B A M _ _ _ _)

lemma splitTableCoeff_eq (r c a : ℕ) (d : TensorDims) (k : Fin 3) (B : Table) (A M : Triple)
    (l : Fin a) (i : Fin (r * restSize d k)) (j : Fin (c * restSize d k)) :
    splitTableCoeff d k A l i j =
      PC.splitCoeff (tableSystem r c a B A) (tablePoint a d M) k l
        (restRows r d k i) (restRows c d k j) := by
  rw [splitTableCoeff, restRows_apply, restRows_apply, PC.splitCoeff, Matrix.of_apply]
  change (if i.modNat.val = j.modNat.val then A k l i.divNat j.divNat else 0) = _
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, tableSystem, toMatrix, of_apply]

private lemma blow_reindex {ι κ ι' κ' α : Type} [Fintype κ] [Fintype κ'] [Fintype α]
    {d : ℕ} (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ)
    (N : α → Matrix (Fin d) (Fin d) ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (PC.blow (B.submatrix e f) (fun l => (A l).submatrix e f) N).rank =
      (PC.blow B A N).rank := by
  exact Matrix.rank_submatrix (PC.blow B A N)
    (Equiv.prodCongr e (Equiv.refl _)) (Equiv.prodCongr f (Equiv.refl _))

theorem splitScore (r c a : ℕ) (d : TensorDims) (k : Fin 3) (B : Table) (A M : Triple)
    (N : Tables) :
    tensorScore r c a d B A (Function.update M k N) =
      tableScore (r * restSize d k) (c * restSize d k) a (d k)
        (splitTableBase d k a B A M) (splitTableCoeff d k A) N := by
  let S := tableSystem r c a B A
  let P := tablePoint a d M
  let Q := fun l : Fin a => toMatrix (d k) (d k) (N l)
  have point : ∀ j (l : Fin a) (u v : Fin (d j)), Function.update M k N j l u v =
      Function.update P k Q j l u v := by
    intro j l u v
    by_cases eq : j = k
    · subst j
      rw [Function.update_self, Function.update_self]
      rfl
    rw [Function.update_of_ne eq, Function.update_of_ne eq]
    rfl
  have left := tensorScore_eq (B := B) (A := A) S (Function.update P k Q)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) point
  have right := tableScore_eq (B := splitTableBase d k a B A M) (A := splitTableCoeff d k A)
    (N := N) ((PC.splitBase S P k).submatrix (restRows r d k) (restRows c d k))
    (fun l => (PC.splitCoeff S P k l).submatrix (restRows r d k) (restRows c d k)) Q
    (splitTableBase_eq r c a d k B A M) (splitTableCoeff_eq r c a d k B A M)
    (fun _ _ _ => rfl)
  rw [left, right, PC.split_rank, blow_reindex]

end Rigidity.E3.Poly
