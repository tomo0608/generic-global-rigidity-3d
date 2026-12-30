import Rigidity.Euclidean3.Complexity.Tensors.PolyTensorDefs
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSystem

/-! The last tensor coordinate varies fastest. The same convention
extends a matrix row or column index by the three tensor coordinates. -/

namespace Rigidity.E3.Poly
variable {m : ℕ}

def tensorDigit (d : TensorDims) (i : ℕ) : TensorDims :=
  ![i / d 2 / d 1, i / d 2 % d 1, i % d 2]

theorem ComputesDims.digit {D : Args m → TensorDims} {i : Args m → ℕ}
    (h : ComputesDims D) (hi : ComputesNat i) :
    ComputesDims (fun x => tensorDigit (D x) (i x)) := by
  intro k
  fin_cases k
  · exact (hi.div (h 2)).div (h 1)
  · exact (hi.div (h 2)).mod (h 1)
  · exact hi.mod (h 2)

private def toTensor (d : TensorDims) :
    (Fin (d 0) × Fin (d 1)) × Fin (d 2) ≃ Block.TensorIndex d where
  toFun p := Fin.cons (α := fun k => Fin (d k)) p.1.1
    (Fin.cons (α := fun k => Fin (d k.succ)) p.1.2
      (Fin.cons (α := fun k => Fin (d k.succ.succ)) p.2 (fun i => Fin.elim0 i)))
  invFun u := ((u 0,u 1),u 2)
  left_inv _ := rfl
  right_inv u := by funext k; fin_cases k <;> rfl

def tensorEquiv (d : TensorDims) : Fin (tensorSize d) ≃ Block.TensorIndex d :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans (toTensor d))

theorem tensorDigit_eq (d : TensorDims) (i : Fin (tensorSize d)) (k : Fin 3) :
    tensorDigit d i.val k = (tensorEquiv d i k).val := by
  fin_cases k <;> rfl

def tensorRows (r : ℕ) (d : TensorDims) :
    Fin (r * tensorSize d) ≃ Fin r × Block.TensorIndex d :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (tensorEquiv d))

theorem tensorRows_apply (r : ℕ) (d : TensorDims) (i : Fin (r * tensorSize d)) :
    tensorRows r d i = (i.divNat,tensorEquiv d i.modNat) := rfl

theorem tensorSize_card (d : TensorDims) :
    tensorSize d = Fintype.card (Block.TensorIndex d) :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (tensorEquiv d))

end Rigidity.E3.Poly
