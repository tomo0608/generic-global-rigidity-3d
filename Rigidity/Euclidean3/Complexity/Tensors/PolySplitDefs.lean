import Rigidity.Euclidean3.Complexity.Tensors.PolyTensor

/-! Keep class k as the variable block. Evaluate all other classes
by shrinking the k-th tensor dimension to one and using zero there. -/
namespace Rigidity.E3.Poly
variable {m : ℕ}

def restDims (d : TensorDims) (k : Fin 3) : TensorDims := Function.update d k 1

@[simp] theorem restDims_self (d : TensorDims) (k : Fin 3) : restDims d k k = 1 :=
  Function.update_self _ _ _

theorem restDims_of_ne (d : TensorDims) {k j : Fin 3} (h : j ≠ k) :
    restDims d k j = d j := Function.update_of_ne h _ _

def restSize (d : TensorDims) (k : Fin 3) : ℕ := tensorSize (restDims d k)

theorem restSize_mul (d : TensorDims) (k : Fin 3) : restSize d k * d k = tensorSize d := by
  fin_cases k <;> simp [restSize, tensorSize, restDims, Function.update] <;> ring

def splitTableBase (d : TensorDims) (k : Fin 3) (a : ℕ) (B : Table) (A M : Triple) : Table :=
  tensorTable (restDims d k) a B A (Function.update M k 0)

def splitTableCoeff (d : TensorDims) (k : Fin 3) (A : Triple) : Tables :=
  fun l i j => if i % restSize d k = j % restSize d k then
    A k l (i / restSize d k) (j / restSize d k) else 0

variable {D : Args m → TensorDims} {a : Args m → ℕ} {B : Args m → Table} {A M : Args m → Triple}

theorem ComputesDims.restDims (hd : ComputesDims D) (k : Fin 3) :
    ComputesDims (fun x => Poly.restDims (D x) k) := by
  intro j
  by_cases e : j = k
  · subst j
    simpa using (ComputesNat.const (m := m) 1)
  simpa only [restDims_of_ne _ e] using hd j

theorem ComputesDims.restSize (hd : ComputesDims D) (k : Fin 3) :
    ComputesNat (fun x => Poly.restSize (D x) k) := (hd.restDims k).size

theorem computes_splitTableBase (k : Fin 3) (ha : ComputesNat a) (hd : ComputesDims D)
    (hb : ComputesTable B) (hA : ComputesTriple A) (hM : ComputesTriple M) :
    ComputesTable (fun x => splitTableBase (D x) k (a x) (B x) (A x) (M x)) := by
  apply computes_tensor ha (hd.restDims k) hb hA
  intro j
  by_cases e : j = k
  · subst j
    simp only [Function.update_self]
    exact ComputesRat.const 0
  simpa only [Function.update_of_ne e] using hM j

theorem computes_splitTableCoeff (k : Fin 3) (hd : ComputesDims D) (hA : ComputesTriple A) :
    ComputesTables (fun x => splitTableCoeff (D x) k (A x)) := by
  have sz := (hd.restSize k).weaken.weaken.weaken
  have i := (proj (Fin.succ (0 : Fin (m+2)))).natLength
  have j := (proj (0 : Fin (m+3))).natLength
  have access : ComputesTable (fun z : Args (m+1) => A (Fin.tail z) k (z 0).length) := hA k
  exact (i.mod sz).iteRat (j.mod sz) (access.weaken.weaken.get (i.div sz) (j.div sz)) (.const 0)

end Rigidity.E3.Poly
