import Rigidity.Euclidean3.Complexity.PartialCommutation.PCLayers

/-! A selected block in the last layer realizes a single power entry. -/
noncomputable section
open Finset Matrix
open scoped Classical Kronecker
namespace Rigidity.E3.PC
variable {σ α : Type} {d : Fin 3 → ℕ} [Fintype σ] [DecidableEq σ] [Fintype α]
    (A : System σ σ α) (t : ℕ) (a b : σ) (M : Point α d)

theorem System.entryPencil_gt :
    Fintype.card (Fin (t+1) × σ) * Block.volume d < ((A.entryPencil t a b).eval M).rank ↔
      ∃ u v, (A.eval M ^ t) (a,u) (b,v) ≠ 0 := by
  let s := fun _ : Unit => a
  let g := fun _ : Unit => (Fin.last t,b)
  let W := (1 : Matrix σ σ ℚ)
  have sub := congrArg (fun X => Matrix.submatrix X
    (Prod.map (id : Unit → Unit) (id : Block.TensorIndex d → _))
    (Prod.map g (id : Block.TensorIndex d → _))) (A.layerSeries t s W M)
  dsimp only at sub
  rw [Matrix.submatrix_add,Pi.add_apply,Pi.add_apply,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id] at sub
  rw [entryPencil,layers,realize_select,realize_gt_iff _ _ _ _ _ (A.layerStep_nil t M),
    select_eval,select_eval,select_eval]
  have adj :
      ((A.layerValues t s W M).submatrix
        (Prod.map (id : Unit → Unit) (id : Block.TensorIndex d → _))
        (Prod.map g (id : Block.TensorIndex d → _))) ≠ 0 ↔
      ∃ u v, (A.eval M ^ t) (a,u) (b,v) ≠ 0 := by
    have entry (i j : Unit) (u v : Block.TensorIndex d) :
        (A.layerValues t s W M) (i,u) (g j,v) = (A.eval M ^ t) (a,u) (b,v) := by
      simp [layerValues,g,s,W,unitTensor,Matrix.one_kronecker_one]
    constructor
    · intro h
      by_contra! z
      apply h
      ext ⟨i,u⟩ ⟨j,v⟩
      exact (entry i j u v).trans (z u v)
    rintro ⟨u,v,h⟩ e
    exact h ((entry () () u v).symm.trans (congrFun (congrFun e ((),u)) ((),v)))
  rw [← sub] at adj
  exact adj

end Rigidity.E3.PC
