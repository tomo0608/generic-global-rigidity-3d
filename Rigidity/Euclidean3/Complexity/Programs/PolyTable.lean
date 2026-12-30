import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrix

/-! Polynomial-time entry access for arbitrary tables, with the row and
column passed in unary. The user of a table can calculate its two indices
from any of the other inputs. -/
namespace Rigidity.E3.Poly
variable {m : ℕ} {N : Args m → Table} {i j : Args m → ℕ}

def ComputesTable (N : Args m → Table) : Prop :=
  ComputesRat (fun z : Args (m+2) =>
    N (Fin.tail (Fin.tail z)) (z (Fin.succ 0)).length (z 0).length)

theorem Computes.table {u : Args m → Word} (h : Computes u) :
    ComputesTable (fun x => Poly.entry (u x)) :=
  h.weaken.weaken.entry (proj _).natLength (proj _).natLength

namespace ComputesTable

theorem get (h : ComputesTable N) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => N x (i x) (j x)) := by
  unfold ComputesTable at h
  let args (x : Args m) : Args (m+2) := Fin.cons (unary (j x)) (Fin.cons (unary (i x)) x)
  have p (a : Fin (m+2)) : Computes (fun x => args x a) := by
    cases a using Fin.cases with
    | zero => exact hj
    | succ a =>
      cases a using Fin.cases with
      | zero => exact hi
      | succ a => exact proj a
  apply (h.comp (g := fun a x => args x a) p).congr
  intro x
  simp only [args,Fin.tail_cons,Fin.cons_zero,Fin.cons_succ,unary_length]

theorem weaken (h : ComputesTable N) :
    ComputesTable (fun z : Args (m+1) => N (Fin.tail z)) := by
  unfold ComputesTable at *
  let args (z : Args (m+3)) : Args (m+2) :=
    Fin.cons (z 0) (Fin.cons (z (Fin.succ 0)) (Fin.tail (Fin.tail (Fin.tail z))))
  have p (a : Fin (m+2)) : Computes (fun z => args z a) := by
    cases a using Fin.cases with
    | zero => exact proj 0
    | succ a =>
      cases a using Fin.cases with
      | zero => exact proj (Fin.succ 0)
      | succ a => exact proj a.succ.succ.succ
  apply (h.comp (g := fun a z => args z a) p).congr
  intro z
  simp only [args,Fin.tail_cons,Fin.cons_zero,Fin.cons_succ]

theorem matrix (h : ComputesTable N) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesMatrix i j N := ComputesMatrix.ofEntries hi hj h

end ComputesTable
end Rigidity.E3.Poly
