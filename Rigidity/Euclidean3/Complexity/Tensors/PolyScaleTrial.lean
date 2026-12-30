import Rigidity.Euclidean3.Complexity.Programs.PolyProbe
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


def scaleTriple (z : ℕ) (M : Triple) : Triple := fun k l i j => (z : ℚ) * M k l i j

def scaleScore (r c a : ℕ) (B : Table) (A : Triple) (x : State) (z : ℕ) :=
  tensorScore r c a x.dims B A (scaleTriple z x.data)

def scaleTrial (r c a : ℕ) (B : Table) (A : Triple) (x : State) : State :=
  let z := (PC.bestThrough (scaleScore r c a B A x) (c * tensorSize x.dims)).1
  ⟨x.level,x.dims,scaleTriple z x.data⟩

def wins (r c a : ℕ) (B : Table) (A : Triple) (x : State) :=
  if prefixRank B c r * tensorSize x.dims < tensorScore r c a x.dims B A x.data then 1 else 0

variable {a : ℕ} {B : Table} {A : Triple} {x : State}

theorem wins_iff :
    wins r c a B A x = 1 ↔
      (toMatrix r c B).rank * tensorSize x.dims < tensorScore r c a x.dims B A x.data := by
  simp [wins,prefixRank_eq]

theorem scaleScore_eq (r c a : ℕ) (B : Table) (A : Triple) (x : State) (z : ℕ) :
    scaleScore r c a B A x z =
      ((normalizedSystem r c a B A).eval
         (PC.scalePoint (z : ℚ) (tablePoint a x.dims x.data))).rank := by
  have e : tablePoint a x.dims (scaleTriple z x.data) =
      PC.scalePoint (z : ℚ) (tablePoint a x.dims x.data) := by
    funext k l
    ext i j
    rfl
  rw [scaleScore,tensorScore_tablePoint,e,normalizedSystem_rank]

theorem scaleTrial_wins
    (hit : (normalizedSystem r c a B A).detects (tablePoint a x.dims x.data)) :
    wins r c a B A (scaleTrial r c a B A x) = 1 := by
  let T := normalizedSystem r c a B A
  obtain ⟨b,inc⟩ := T.gain_of_detects (normalizedSystem_base ..) hit
  have width := (Fintype.card_congr (normalCols r c B)).trans (Fintype.card_fin _)
  have b' : T.bestScale (tablePoint a x.dims x.data) ≤ c*tensorSize x.dims :=
    b.trans_eq (congrArg₂ Nat.mul width (tensorSize_card _).symm)
  have inc' : (toMatrix r c B).rank * tensorSize x.dims <
      scaleScore r c a B A x (T.bestScale (tablePoint a x.dims x.data)) := by
    rw [scaleScore_eq,tensorSize_card]
    exact lt_of_eq_of_lt (congrArg (fun n => n * Block.volume x.dims) (Fintype.card_fin _).symm) inc
  obtain ⟨_,eq,hi⟩ := PC.bestThrough_spec (scaleScore r c a B A x) (c*tensorSize x.dims)
  exact wins_iff.mpr (inc'.trans_le ((hi _ b').trans_eq eq))

variable {r' c' a' z : Args m → ℕ} {B' : Args m → Table} {A' : Args m → Triple}
    {X : Args m → State}

theorem computes_scaleTriple (hz : ComputesNat z) (hA : ComputesTriple A') :
    ComputesTriple (fun x => scaleTriple (z x) (A' x)) :=
  fun k => hz.ratCast.weaken.weaken.weaken.mul (hA k)

theorem computes_scaleTrial (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a') (hb : ComputesTable B') (hA : ComputesTriple A') (hx : ComputesState X) :
    ComputesState (fun x => scaleTrial (r' x) (c' x) (a' x) (B' x) (A' x) (X x)) := by
  have z := (hc.mul hx.dims.size).bestThrough
    (fun x => scaleScore (r' x) (c' x) (a' x) (B' x) (A' x) (X x))
    (computes_tensorScore hr.weaken hc.weaken ha.weaken hx.dims.weaken hb.weaken hA.weaken
      (computes_scaleTriple (proj 0).natLength hx.data.weaken))
  exact ⟨hx.level,hx.dims,computes_scaleTriple z hx.data⟩

theorem computes_wins (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a') (hb : ComputesTable B') (hA : ComputesTriple A') (hx : ComputesState X) :
    ComputesNat (fun x => wins (r' x) (c' x) (a' x) (B' x) (A' x) (X x)) := by
  apply (((computes_prefixRank hb hc hr).mul hx.dims.size).ifLt
    (computes_tensorScore hr hc ha hx.dims hb hA hx.data)
    (const (unary 1)) (const (unary 0))).congr
  intro x
  simp only [wins,apply_ite unary]

end Rigidity.E3.Poly
