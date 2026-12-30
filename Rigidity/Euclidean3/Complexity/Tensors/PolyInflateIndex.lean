import Rigidity.Euclidean3.Complexity.Tensors.PolyPad
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCInflate

/-! Concatenate the three classes of expanded variables. Within a class
the variable number comes first, then its old row and column, with the
column varying fastest. -/
namespace Rigidity.E3.Poly

def varSize (a : ℕ) (d : TensorDims) :=
  a*(d 0*d 0) + a*(d 1*d 1) + a*(d 2*d 2)

def varOffset (a : ℕ) (d : TensorDims) : TensorDims :=
  ![0, a*(d 0*d 0), a*(d 0*d 0) + a*(d 1*d 1)]

def varCode (a : ℕ) (d : TensorDims) (k : Fin 3) (i x y : ℕ) :=
  varOffset a d k + (y + d k * x + (d k * d k)*i)

private def threeSum (F : Fin 3 → Type) :
    ((F 0 ⊕ F 1) ⊕ F 2) ≃ (Σ k, F k) where
  toFun
    | .inl (.inl x) => ⟨0,x⟩
    | .inl (.inr x) => ⟨1,x⟩
    | .inr x => ⟨2,x⟩
  invFun p := Fin.cases (motive := fun k => F k → (F 0 ⊕ F 1) ⊕ F 2)
    (fun x => .inl (.inl x)) (fun k =>
      Fin.cases (motive := fun j => F j.succ → (F 0 ⊕ F 1) ⊕ F 2)
        (fun x => .inl (.inr x)) (fun j =>
          Fin.cases (motive := fun l => F l.succ.succ → (F 0 ⊕ F 1) ⊕ F 2)
            (fun x => .inr x) (fun l => Fin.elim0 l) j) k) p.1 p.2
  left_inv := by rintro ((x|x)|x) <;> rfl
  right_inv := by rintro ⟨k,x⟩; fin_cases k <;> rfl

private def varSlot (a n : ℕ) : Fin (a * (n*n)) ≃ Fin a × Fin n × Fin n :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def varEquiv (a : ℕ) (d : TensorDims) :
    Fin (varSize a d) ≃ PC.ExpandedVar (Fin a) d :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((threeSum (fun k => Fin (a*(d k*d k)))).trans
        (Equiv.sigmaCongrRight (fun k => varSlot a (d k)))))

theorem varEquiv_tag (a : ℕ) (d : TensorDims) (k : Fin 3) (i : Fin a) (x y : Fin (d k)) :
    ((varEquiv a d).symm (PC.tag k i x y)).val = varCode a d k i.val x.val y.val := by
  fin_cases k
  · exact (Nat.zero_add (y.val + d 0 * x.val + (d 0 * d 0) * i.val)).symm
  · rfl
  · rfl

theorem varEquiv_eq_tag (a : ℕ) (d : TensorDims) (k : Fin 3) (p : Fin (varSize a d))
    (i : Fin a) (x y : Fin (d k)) :
    varEquiv a d p = PC.tag k i x y ↔ p.val = varCode a d k i.val x.val y.val := by
  rw [← varEquiv_tag,Fin.val_inj,Equiv.eq_symm_apply]

variable {m : ℕ} {D : Args m → TensorDims} {a i u v : Args m → ℕ}

theorem computes_varSize (ha : ComputesNat a) (hd : ComputesDims D) :
    ComputesNat (fun x => varSize (a x) (D x)) :=
  ((ha.mul ((hd 0).mul (hd 0))).add (ha.mul ((hd 1).mul (hd 1)))).add
    (ha.mul ((hd 2).mul (hd 2)))

theorem computes_varOffset (ha : ComputesNat a) (hd : ComputesDims D) :
    ComputesDims (fun x => varOffset (a x) (D x)) := by
  intro k
  fin_cases k
  · exact ComputesNat.const 0
  · exact ha.mul ((hd 0).mul (hd 0))
  · exact (ha.mul ((hd 0).mul (hd 0))).add (ha.mul ((hd 1).mul (hd 1)))

theorem computes_varCode (k : Fin 3) (ha : ComputesNat a) (hd : ComputesDims D)
    (hi : ComputesNat i) (hu : ComputesNat u) (hv : ComputesNat v) :
    ComputesNat (fun x => varCode (a x) (D x) k (i x) (u x) (v x)) :=
  (computes_varOffset ha hd k).add
    ((hv.add ((hd k).mul hu)).add (((hd k).mul (hd k)).mul hi))

end Rigidity.E3.Poly
