import Rigidity.Euclidean3.Complexity.Pencils.PolyRankTime
import Rigidity.Euclidean3.Complexity.Tensors.PolyInflate
import Rigidity.Euclidean3.Complexity.Pencils.PolyNormalize
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


/-- Given a pencil whose normalized rank exceeds its constant rank,
supply a substitution certifying that strict inequality. -/
abbrev Probe := ℕ → ℕ → ℕ → Table → Triple → State

def Probe.Runs (p : Probe) : Prop :=
  ∀ {m : ℕ} {r c a : Args m → ℕ} {B : Args m → Table} {A : Args m → Triple},
    ComputesNat r → ComputesNat c → ComputesNat a → ComputesTable B → ComputesTriple A →
      ComputesState (fun x => p (r x) (c x) (a x) (B x) (A x))

def Probe.Above (p : Probe) (J : Finset (Fin 3)) : Prop :=
  ∀ (r c a : ℕ) (B : Table) (A : Triple), (tableSystem r c a B A).Supported J →
    (toMatrix r c B).rank < (tableSystem r c a B A).pcRank →
    let y := p r c a B A
    (toMatrix r c B).rank * tensorSize y.dims < tensorScore r c a y.dims B A y.data

def Probe.find (p : Probe) (r c a : ℕ) (B : Table) (A : Triple) (x : State) : State :=
  if x.level * tensorSize x.dims < tensorScore r c a x.dims B A x.data then x
  else
    let s := tensorSize x.dims
    let y := p (r*s) (c*s) (varSize a x.dims) (tensorTable x.dims a B A x.data)
      (inflateCoeff x.dims a A)
    ⟨0, x.dims * y.dims, joinTriple x.dims y.dims a x.data y.data⟩

def Probe.solve (p : Probe) (r c a : ℕ) (B : Table) (A : Triple) : State :=
  rankStates r c a B A (p.find r c a B A) c

variable {p : Probe} {J : Finset (Fin 3)} {a : ℕ} {B : Table} {A : Triple}

theorem Probe.Above.finds (hp : p.Above J) (supp : (tableSystem r c a B A).Supported J) :
    FindsGain r c a B A (p.find r c a B A) := by
  intro x valid hi
  unfold Probe.find
  split
  · exact ‹_›
  next low =>
    have eq := le_antisymm (not_lt.mp low) valid.good.high
    have inc := (inflatedSystem_gain_iff r c a x.dims B A x.data valid.good.pos eq).mp hi
    have g := hp _ _ _ _ _ (inflatedSystem_supported r c a x.dims B A x.data supp) inc
    have rank : (toMatrix (r * tensorSize x.dims) (c * tensorSize x.dims)
        (tensorTable x.dims a B A x.data)).rank = x.level * tensorSize x.dims :=
      (inflatedSystem_base_rank r c a x.dims B A x.data).trans eq
    dsimp only at g ⊢
    rw [rank,tensorScore_inflate,mul_assoc] at g
    rw [tensorSize_mul]
    exact g

theorem Probe.Above.correct (hp : p.Above J) (supp : (tableSystem r c a B A).Supported J) :
    (p.solve r c a B A).level = (tableSystem r c a B A).pcRank :=
  rankStates_correct (hp.finds supp)

variable {r' c' a' : Args m → ℕ} {B' : Args m → Table} {A' : Args m → Triple}
    {X : Args m → State}

theorem Probe.Runs.find (hp : p.Runs) (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a') (hb : ComputesTable B') (hA : ComputesTriple A') (hx : ComputesState X) :
    ComputesState (fun x => p.find (r' x) (c' x) (a' x) (B' x) (A' x) (X x)) := by
  have d := hx.dims
  have y := hp (hr.mul d.size) (hc.mul d.size) (computes_varSize ha d)
    (computes_tensor ha d hb hA hx.data) (computes_inflateCoeff d ha hA)
  exact (hx.level.mul d.size).ltState (computes_tensorScore hr hc ha d hb hA hx.data) hx
    ⟨.const 0,d.mul y.dims,computes_joinTriple d y.dims ha hx.data y.data⟩

theorem Probe.Runs.solve (hp : p.Runs) (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a') (hb : ComputesTable B') (hA : ComputesTriple A') :
    ComputesState (fun x => p.solve (r' x) (c' x) (a' x) (B' x) (A' x)) :=
  computes_rankStates hr hc ha hb hA (fun hX => hp.find hr.weaken.weaken hc.weaken.weaken
    ha.weaken.weaken hb.weaken.weaken hA.weaken.weaken hX)

end Rigidity.E3.Poly
