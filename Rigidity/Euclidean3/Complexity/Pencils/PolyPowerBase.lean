import Rigidity.Euclidean3.Complexity.Pencils.PolyPowerReduction
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


/-- Without active classes, the scalar substitution already exposes
each nonzero block, including for the zeroth power. -/
def PowerRoutine.empty : PowerRoutine := fun _ _ _ _ _ _ _ => zeroState

theorem PowerRoutine.empty_runs : PowerRoutine.empty.Runs := by
  intro m q a B A j u v _ _ _ _ _ _ _
  exact computes_zeroState

theorem PowerRoutine.empty_solves : PowerRoutine.empty.Solves ∅ := by
  intro q a B A j u v supp hit
  obtain ⟨i,k,hi,hk,h⟩ := hit
  exact ⟨i,k,hi,hk,PC.PowerTest.empty_solves _ _ _ _ supp h⟩

theorem PowerRoutine.Solves.rank {p : PowerRoutine} {J : Finset (Fin 3)} (hp : p.Solves J)
    {a : ℕ} {B : Table} {A : Triple} (supp : (tableSystem r c a B A).Supported J) :
    (p.probe.solve r c a B A).level = (tableSystem r c a B A).pcRank :=
  Probe.Above.correct (p := p.probe) (PowerRoutine.Solves.above hp) supp

theorem PowerRoutine.Runs.rank {p : PowerRoutine} (hp : p.Runs)
    {r' c' a : Args m → ℕ} {B : Args m → Table} {A : Args m → Triple}
    (hr : ComputesNat r') (hc : ComputesNat c') (ha : ComputesNat a)
    (hb : ComputesTable B) (hA : ComputesTriple A) :
    ComputesNat (fun x => (p.probe.solve (r' x) (c' x) (a x) (B x) (A x)).level) :=
  (Probe.Runs.solve (p := p.probe) (PowerRoutine.Runs.probe hp) hr hc ha hb hA).level

end Rigidity.E3.Poly
