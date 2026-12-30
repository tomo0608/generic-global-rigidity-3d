import Rigidity.Euclidean3.Complexity.Matrices.PolyPivot
import Rigidity.Euclidean3.Complexity.Matrices.PolyInverse

/-! Normalizing a coefficient uses the row and column order chosen for
the base matrix, followed by the same two block operations as the base. -/
namespace Rigidity.E3.Poly

def sumVal {n m : ℕ} : Fin n ⊕ Fin m → ℕ := Sum.elim Fin.val (fun i => n+i.val)

@[simp] theorem sumVal_inl {n m : ℕ} (i : Fin n) : sumVal (m := m) (.inl i) = i.val := rfl
@[simp] theorem sumVal_inr {n m : ℕ} (i : Fin m) : sumVal (n := n) (.inr i) = n+i.val := rfl

def orderedCoeff (r c : ℕ) (B U : Table) : Table :=
  fun i j => U (orderedPivotRow r c B i) (orderedPivotCol r c B j)

namespace Normalize

def delta (i j : ℕ) : ℚ := if i = j then 1 else 0

def leftTable (n : ℕ) (T : Table) : Table :=
  let V := inverseTable n T
  fun i j => if i < n then (if j < n then V i j else 0)
    else if j < n then -(matMul n T V i j) else delta i j

def rightTable (n : ℕ) (T : Table) : Table :=
  fun i j => if i < n then
    (if j < n then delta i j else -(matMul n (inverseTable n T) T i j))
    else if j < n then 0 else delta i j

end Normalize

def normalizeCoeff (r c : ℕ) (B U : Table) : Table :=
  let n := prefixRank B c r
  let T := pivotTable r c B
  matMul c (matMul r (Normalize.leftTable n T) (orderedCoeff r c B U)) (Normalize.rightTable n T)

variable {m : ℕ} {r c i j n : Args m → ℕ} {B U : Args m → Table}

theorem ComputesNat.iteLtRat (hi : ComputesNat i) (hj : ComputesNat j)
    {p q : Args m → ℚ} (hp : ComputesRat p) (hq : ComputesRat q) :
    ComputesRat (fun x => if i x < j x then p x else q x) := by
  apply (hi.ifLt hj hp.bits hq.bits).congr
  intro x
  simp only [apply_ite encodeRat]

theorem ComputesTable.matMul (hb : ComputesTable B) (hn : ComputesNat n) (hu : ComputesTable U) :
    ComputesTable (fun x => Poly.matMul (n x) (B x) (U x)) := by
  unfold ComputesTable Poly.matMul
  apply ComputesRat.sumNat hn.weaken.weaken
  exact (hb.weaken.weaken.weaken.get (proj (Fin.succ (Fin.succ 0))).natLength
    (proj 0).natLength).mul (hu.weaken.weaken.weaken.get (proj 0).natLength
      (proj (Fin.succ 0)).natLength)

theorem computes_orderedCoeff (hr : ComputesNat r) (hc : ComputesNat c) (hb : ComputesTable B)
    (hu : ComputesTable U) : ComputesTable (fun x => orderedCoeff (r x) (c x) (B x) (U x)) :=
  hu.weaken.weaken.get (computes_orderedPivotRow hr.weaken.weaken hc.weaken.weaken
    hb.weaken.weaken (proj (Fin.succ 0)).natLength)
    (computes_orderedPivotCol hr.weaken.weaken hc.weaken.weaken hb.weaken.weaken (proj 0).natLength)

namespace Normalize

theorem computes_leftTable (hn : ComputesNat n) (hb : ComputesTable B) :
    ComputesTable (fun x => leftTable (n x) (B x)) := by
  have i := (proj (Fin.succ (0 : Fin (m+1)))).natLength
  have j := (proj (0 : Fin (m+2))).natLength
  have inv := computes_inverseTable hn hb
  exact i.iteLtRat hn.weaken.weaken (j.iteLtRat hn.weaken.weaken (inv.weaken.weaken.get i j) (.const 0))
    (j.iteLtRat hn.weaken.weaken ((hb.matMul hn inv).weaken.weaken.get i j).neg (i.iteRat j (.const 1) (.const 0)))

theorem computes_rightTable (hn : ComputesNat n) (hb : ComputesTable B) :
    ComputesTable (fun x => rightTable (n x) (B x)) := by
  have i := (proj (Fin.succ (0 : Fin (m+1)))).natLength
  have j := (proj (0 : Fin (m+2))).natLength
  have e := i.iteRat j (ComputesRat.const 1) (ComputesRat.const 0)
  exact i.iteLtRat hn.weaken.weaken (j.iteLtRat hn.weaken.weaken e
    (((computes_inverseTable hn hb).matMul hn hb).weaken.weaken.get i j).neg)
      (j.iteLtRat hn.weaken.weaken (.const 0) e)

end Normalize

theorem computes_normalizeCoeff (hr : ComputesNat r) (hc : ComputesNat c)
    (hb : ComputesTable B) (hu : ComputesTable U) :
    ComputesTable (fun x => normalizeCoeff (r x) (c x) (B x) (U x)) := by
  have hn := computes_prefixRank hb hc hr
  have ht := computes_pivotTable hr hc hb
  exact ((Normalize.computes_leftTable hn ht).matMul hr (computes_orderedCoeff hr hc hb hu)).matMul
    hc (Normalize.computes_rightTable hn ht)

end Rigidity.E3.Poly
