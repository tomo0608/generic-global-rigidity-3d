import Rigidity.Euclidean3.Complexity.Tensors.PolyBoost
import Rigidity.Euclidean3.Complexity.Programs.PolyState
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRankLoop
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open Function

def zeroState : State := ⟨0,fun _ => 1,fun _ _ _ _ => 0⟩

/-- A candidate of any size is tested before it can reach the accumulator. -/
def checkedGain (r c a : ℕ) (B : Table) (A : Triple) (x y : State) : State :=
  if x.level * tensorSize y.dims < tensorScore r c a y.dims B A y.data then
    boostState r c a y.dims B A y.data x.level
  else x

def rankStates (r c a : ℕ) (B : Table) (A : Triple) (find : State → State) (t : ℕ) :=
  (fun x => checkedGain r c a B A x (find x))^[t] zeroState

variable {a : ℕ} {B : Table} {A : Triple} {x : State}

theorem valid_zeroState : ValidState r c a B A zeroState := by
  refine ⟨⟨fun _ => Nat.one_pos,fun _ _ _ => Nat.coprime_one_left _,?_⟩,?_,?_,?_⟩
  · simp [zeroState]
  · intro k
    change 1 ≤ 4 * 256^128 * (r + c + 1)^2
    exact Nat.succ_le_of_lt (by positivity)
  · exact fun _ _ _ _ => ⟨0,Nat.zero_le _,by simp [zeroState]⟩
  refine State.ext ?_ ?_ ?_
  · rfl
  · rfl
  funext k l i j
  simp [cutState,cutTriple,cutTables,zeroState]

theorem ValidState.level_le (h : ValidState r c a B A x) :
    x.level ≤ (tableSystem r c a B A).pcRank := by
  have g := h.good.high
  rw [tensorSize_card,tensorScore_tablePoint] at g
  exact Nat.le_of_mul_le_mul_right
    (g.trans (((tableSystem r c a B A).pcRank_le).mp le_rfl _ _)) (PC.volume_pos h.good.pos)

theorem system_width (r c a : ℕ) (B : Table) (A : Triple) :
    (tableSystem r c a B A).pcRank ≤ c := by
  let S := tableSystem r c a B A
  simpa using S.pcRank_le.mpr S.bounded_width

variable {find : State → State}

theorem rankStates_succ (t : ℕ) :
    rankStates r c a B A find (t+1) =
      checkedGain r c a B A (rankStates r c a B A find t) (find (rankStates r c a B A find t)) :=
  iterate_succ_apply' _ _ _

theorem rankStates_valid (t : ℕ) : ValidState r c a B A (rankStates r c a B A find t) := by
  induction t with
  | zero => exact valid_zeroState
  | succ t ih =>
    rw [rankStates_succ,checkedGain]
    split
    · next hi => exact boostState_spec hi
    exact ih

def FindsGain (r c a : ℕ) (B : Table) (A : Triple) (find : State → State) : Prop :=
  ∀ x, ValidState r c a B A x → x.level < (tableSystem r c a B A).pcRank →
    x.level * tensorSize (find x).dims < tensorScore r c a (find x).dims B A (find x).data

theorem rankStates_level (ok : FindsGain r c a B A find) (t : ℕ) :
    (rankStates r c a B A find t).level = min t (tableSystem r c a B A).pcRank := by
  induction t with
  | zero => exact (Nat.zero_min _).symm
  | succ t ih =>
    have before := rankStates_valid (r := r) (c := c) (a := a) (B := B) (A := A) (find := find) t
    have after := (rankStates_valid (r := r) (c := c) (a := a) (B := B) (A := A)
      (find := find) (t+1)).level_le
    rw [rankStates_succ,checkedGain] at after ⊢
    split
    · next gain =>
        rw [if_pos gain] at after
        simp only [boostState] at after ⊢
        omega
    next low =>
      have stop := not_lt.mp (mt (ok _ before) low)
      omega

theorem rankStates_correct (ok : FindsGain r c a B A find) :
    (rankStates r c a B A find c).level = (tableSystem r c a B A).pcRank :=
  (rankStates_level ok c).trans (min_eq_right (system_width ..))

end Rigidity.E3.Poly
