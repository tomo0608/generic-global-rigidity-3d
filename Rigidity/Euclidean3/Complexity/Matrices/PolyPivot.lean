import Rigidity.Euclidean3.Complexity.Matrices.PolyPivotMinor

/-! Uniform polynomial bit computation of the pivot permutations,
including the queries to rational rank on prefixes of the table. -/
namespace Rigidity.E3.Poly
variable {m : ℕ} {r c i : Args m → ℕ} {B : Args m → Table}

theorem computes_prefixRank (hb : ComputesTable B) (hc : ComputesNat c) (hr : ComputesNat r) :
    ComputesNat (fun x => prefixRank (B x) (c x) (r x)) :=
  (hb.matrix hr hc).bits.elimRank.natLength

theorem computes_orderedPivotRow (hr : ComputesNat r) (hc : ComputesNat c)
    (hb : ComputesTable B) (hi : ComputesNat i) :
    ComputesNat (fun x => orderedPivotRow (r x) (c x) (B x) (i x)) :=
  PivotOrder.computes_order (F := fun x => prefixRank (B x) (c x))
    hr (computes_prefixRank hb.weaken hc.weaken (proj 0).natLength) hi

theorem computes_pivotTranspose (hr : ComputesNat r) (hc : ComputesNat c)
    (hb : ComputesTable B) : ComputesTable (fun x => pivotTranspose (r x) (c x) (B x)) :=
  hb.weaken.weaken.get (computes_orderedPivotRow hr.weaken.weaken hc.weaken.weaken
    hb.weaken.weaken (proj 0).natLength) (proj (Fin.succ 0)).natLength

theorem computes_orderedPivotCol (hr : ComputesNat r) (hc : ComputesNat c)
    (hb : ComputesTable B) (hi : ComputesNat i) :
    ComputesNat (fun x => orderedPivotCol (r x) (c x) (B x) (i x)) :=
  computes_orderedPivotRow hc (computes_prefixRank hb hc hr) (computes_pivotTranspose hr hc hb) hi

theorem computes_pivotTable (hr : ComputesNat r) (hc : ComputesNat c)
    (hb : ComputesTable B) : ComputesTable (fun x => pivotTable (r x) (c x) (B x)) :=
  hb.weaken.weaken.get (computes_orderedPivotRow hr.weaken.weaken hc.weaken.weaken
    hb.weaken.weaken (proj (Fin.succ 0)).natLength)
    (computes_orderedPivotCol hr.weaken.weaken hc.weaken.weaken hb.weaken.weaken (proj 0).natLength)

end Rigidity.E3.Poly
