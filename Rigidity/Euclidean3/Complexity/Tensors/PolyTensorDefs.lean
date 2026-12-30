import Rigidity.Euclidean3.Complexity.Programs.PolyTables

/-! Uniform access to three tensor dimensions and to three indexed
families of rational tables. -/
namespace Rigidity.E3.Poly
variable {m : ℕ}

abbrev TensorDims := Fin 3 → ℕ
abbrev Triple := Fin 3 → Tables

def ComputesTriple (T : Args m → Triple) : Prop :=
  ∀ k, ComputesTables (fun x => T x k)

def ComputesDims (D : Args m → TensorDims) : Prop :=
  ∀ k, ComputesNat (fun x => D x k)

theorem ComputesDims.weaken {D : Args m → TensorDims} (h : ComputesDims D) :
    ComputesDims (fun x : Args (m+1) => D (Fin.tail x)) := fun k => (h k).weaken

theorem ComputesTriple.weaken {T : Args m → Triple} (h : ComputesTriple T) :
    ComputesTriple (fun x : Args (m+1) => T (Fin.tail x)) := fun k => (h k).weaken

def tensorSize (d : TensorDims) : ℕ := d 0 * d 1 * d 2

theorem tensorSize_eq (d : TensorDims) : tensorSize d = ∏ k, d k := (Fin.prod_univ_three d).symm

theorem ComputesDims.size {D : Args m → TensorDims} (h : ComputesDims D) :
    ComputesNat (fun x => tensorSize (D x)) := ((h 0).mul (h 1)).mul (h 2)

end Rigidity.E3.Poly
