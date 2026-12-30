import Rigidity.Euclidean3.Complexity.Tensors.PolyScaleTrial
import Rigidity.Euclidean3.Complexity.Tensors.PolySquareDefs
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


abbrev PowerRoutine := ℕ → ℕ → Table → Triple → ℕ → ℕ → ℕ → State

def PowerRoutine.Runs (p : PowerRoutine) : Prop :=
  ∀ {m : ℕ} {q a : Args m → ℕ} {B : Args m → Table} {A : Args m → Triple}
      {j u v : Args m → ℕ},
    ComputesNat q → ComputesNat a → ComputesTable B → ComputesTriple A →
    ComputesNat j → ComputesNat u → ComputesNat v →
      ComputesState (fun x => p (q x) (a x) (B x) (A x) (j x) (u x) (v x))

def PowerRoutine.Solves (p : PowerRoutine) (J : Finset (Fin 3)) : Prop :=
  ∀ q a B A j u v, (tableSystem q q a B A).Supported J → PossibleHit q a B A j u v →
    TableHit q a B A j u v (p q a B A j u v)

def trialLimit (r c : ℕ) := r * PC.gapBound (r+c)^3

def PowerRoutine.ask (p : PowerRoutine) (r c a : ℕ) (B : Table) (A : Triple)
    (x : Bool → ℕ) (j : ℕ) : State :=
  p (squareSize r c B) a 0 (squareTriple r c B A) (j+1) (x true) (r + x false)

def PowerRoutine.test (p : PowerRoutine) (r c a : ℕ) (B : Table) (A : Triple)
    (x : Bool → ℕ) (j : ℕ) : State :=
  scaleTrial r c a B A (p.ask r c a B A x j)

def PowerRoutine.score (p : PowerRoutine) (r c a : ℕ) (B : Table) (A : Triple)
    (x : Bool → ℕ) (j : ℕ) : ℕ := wins r c a B A (p.test r c a B A x j)

def PowerRoutine.probe (p : PowerRoutine) : Probe := fun r c a B A =>
  let result := PC.search3 (p.score r c a B A) (r+c) (trialLimit r c)
  p.test r c a B A result.1 result.2

variable {p : PowerRoutine} {r' c' a' : Args m → ℕ} {B' : Args m → Table}
    {A' : Args m → Triple} {x : Args m → Bool → ℕ} {j : Args m → ℕ}

theorem PowerRoutine.Runs.test (hp : p.Runs) (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a') (hb : ComputesTable B') (hA : ComputesTriple A')
    (ht : ComputesNat (fun z => x z true)) (hf : ComputesNat (fun z => x z false))
    (hj : ComputesNat j) :
    ComputesState (fun z => p.test (r' z) (c' z) (a' z) (B' z) (A' z) (x z) (j z)) :=
  computes_scaleTrial hr hc ha hb hA
    (hp (computes_squareSize hr hc hb) ha (B := fun _ => 0) (ComputesRat.const 0)
      (computes_squareTriple hr hc hb hA) (hj.add (.const 1)) ht (hr.add hf))

theorem PowerRoutine.Runs.probe (hp : p.Runs) : p.probe.Runs := by
  intro m r c a B A hr hc ha hb hA
  have g := (hr.add hc).gapBound
  have lim : ComputesNat (fun z => trialLimit (r z) (c z)) := by
    simp only [trialLimit,pow_succ,pow_zero,one_mul]
    exact hr.mul ((g.mul g).mul g)

  obtain ⟨pair,last⟩ := (hr.add hc).search3 lim
    (fun z => p.score (r z) (c z) (a z) (B z) (A z))
    (computes_wins hr.weaken.weaken.weaken hc.weaken.weaken.weaken ha.weaken.weaken.weaken
      hb.weaken.weaken.weaken hA.weaken.weaken.weaken
      (hp.test hr.weaken.weaken.weaken hc.weaken.weaken.weaken ha.weaken.weaken.weaken
        hb.weaken.weaken.weaken hA.weaken.weaken.weaken
        (x := fun z b => if b then (z (Fin.succ 0)).length else (z 0).length)
        (proj (Fin.succ 0)).natLength (proj 0).natLength (proj (Fin.succ (Fin.succ 0))).natLength))
  exact hp.test hr hc ha hb hA (pair true) (pair false) last

end Rigidity.E3.Poly
