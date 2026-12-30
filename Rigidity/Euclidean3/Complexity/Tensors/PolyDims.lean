import Rigidity.Euclidean3.Complexity.Tensors.PolyTensorDefs
import Rigidity.Euclidean3.Complexity.Programs.PolySearchBest
import Rigidity.Euclidean3.Complexity.Arithmetic.PolyUnaryOps
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCReduce
import Mathlib.Data.Nat.GCD.BigOperators

/-! Polynomial-time arithmetic on three unary tensor dimensions.
The largest admissible smaller size is found by a bounded score search.
A score of zero records the absence of a positive candidate. -/
open Finset
namespace Rigidity.E3.Poly
variable {m : ℕ} {D : Args m → TensorDims} {r s a : Args m → ℕ} {k : Args m → Fin 3}

theorem ComputesNat.fin3 (hk : ComputesNat (fun x => (k x).val)) (f : Fin 3 → Args m → Word)
    (hf : ∀ j, Computes (f j)) : Computes (fun x => f (k x) x) := by
  apply (hk.ifEq (.const 0) (hf 0) (hk.ifEq (.const 1) (hf 1) (hf 2))).congr
  intro x
  generalize k x = i
  fin_cases i <;> rfl

theorem ComputesDims.get (hD : ComputesDims D) (hk : ComputesNat (fun x => (k x).val)) :
    ComputesNat (fun x => D x (k x)) :=
  hk.fin3 (fun j x => unary (D x j)) hD

theorem ComputesDims.prod (hD : ComputesDims D) (S : Finset (Fin 3)) :
    ComputesNat (fun x => ∏ j ∈ S, D x j) := by
  induction S using Finset.induction_on with
  | empty => simpa using (ComputesNat.const (m := m) 1)
  | @insert i S hi ih => simpa only [prod_insert hi] using (hD i).mul ih

theorem ComputesDims.volume (hD : ComputesDims D) :
    ComputesNat (fun x => Block.volume (D x)) :=
  (hD.prod univ).congr (fun x => (Block.volume_eq (D x)).symm)

theorem ComputesDims.largest (hD : ComputesDims D) :
    ComputesNat (fun x => (PC.largest (D x)).val) := by
  let c (i : Fin 3) := Poly.const (m := m) (unary i.val)
  apply ((hD 0).bin.ifLe (hD 1).bin
    ((hD 1).bin.ifLe (hD 2).bin (c 2) (c 1))
    ((hD 0).bin.ifLe (hD 2).bin (c 2) (c 0))).congr
  intro x
  simp only [PC.largest]
  split_ifs <;> rfl

private theorem mul_sq_succ (hs : ComputesNat s) (c : ℕ) :
    ComputesNat (fun x => c * (s x + 1)^2) := by
  have t := hs.add (ComputesNat.const 1)
  exact ((ComputesNat.const c).mul (t.mul t)).congr (fun _ => by rw [pow_two])

theorem ComputesNat.gapBound (hs : ComputesNat s) :
    ComputesNat (fun x => PC.gapBound (s x)) :=
  mul_sq_succ hs (4 * 256^128)

theorem ComputesDims.offset (hD : ComputesDims D) (hr : ComputesNat r) :
    ComputesNat (fun x => PC.offset (D x) (r x)) :=
  ((ComputesNat.const 2).mul (((ComputesNat.const 32).mul hr).add (.const 1))).mul hD.volume

theorem ComputesDims.shape (hD : ComputesDims D) (hr : ComputesNat r) :
    ComputesDims (fun x => PC.shape (D x) (r x)) :=
  fun j => ((hD.offset hr).add (.const 1)).add (.const j.val)

/-- The score equals the proposed size precisely when that size is
admissible and positive. -/
def dimScore (d : TensorDims) (j : Fin 3) (a : ℕ) :=
  if a ∈ PC.candidates d j then a else 0

lemma mem_candidates (d : TensorDims) (j : Fin 3) (a : ℕ) :
    a ∈ PC.candidates d j ↔
      a < d j ∧ 0 < a ∧ Nat.gcd a (∏ l ∈ univ.erase j, d l) = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one,Nat.coprime_prod_right_iff]
  simp [PC.candidates]

theorem ComputesDims.dimScore (hD : ComputesDims D) (j : Fin 3) (ha : ComputesNat a) :
    ComputesNat (fun x => Poly.dimScore (D x) j (a x)) := by
  have good := (ha.bin.gcd (hD.prod (univ.erase j)).bin).ifEq (ComputesBin.const 1)
    ha.bits (Poly.const (unary 0))
  apply (ha.ifLt (hD j) ((ComputesNat.const 0).ifLt ha good (Poly.const (unary 0)))
    (Poly.const (unary 0))).congr
  intro x
  simp only [Poly.dimScore,mem_candidates,ite_and,apply_ite unary]

/-- The bounded objective recovers the exact largest candidate. The
original dimension is retained when the candidate set is empty. -/
theorem nextDim_eq_search (d : TensorDims) (j : Fin 3) :
    PC.nextDim d j =
      let b := (PC.bestThrough (dimScore d j) (d j)).2
      if b = 0 then d j else b := by
  obtain ⟨_,eq,top⟩ := PC.bestThrough_spec (dimScore d j) (d j)
  let S := PC.candidates d j
  unfold PC.nextDim
  dsimp only
  by_cases h : S.Nonempty
  · let v := S.max' h
    have m : v ∈ S := max'_mem _ h
    obtain ⟨lt,pos,_⟩ := (mem_candidates d j v).mp m
    have low := top v lt.le
    rw [dimScore,if_pos m] at low
    have nz := (pos.trans_le low).ne'
    have upper : (PC.bestThrough (dimScore d j) (d j)).2 ≤ v := by
      rw [eq,dimScore]
      split
      · next mem => exact le_max' S _ mem
      exact Nat.zero_le _
    rw [dif_pos h,if_neg nz]
    exact le_antisymm low upper
  have z : (PC.bestThrough (dimScore d j) (d j)).2 = 0 := by
    rw [eq,dimScore,if_neg (fun m => h ⟨_,m⟩)]
  rw [dif_neg h,if_pos z]

theorem ComputesDims.nextDim (hD : ComputesDims D) (j : Fin 3) :
    ComputesNat (fun x => PC.nextDim (D x) j) := by
  have b := (hD j).bestThroughScore (fun x => Poly.dimScore (D x) j)
    (hD.weaken.dimScore j (proj 0).natLength)
  apply (b.ifEq (.const 0) (hD j).bits b.bits).congr
  intro x
  simp only [nextDim_eq_search,apply_ite unary]

theorem ComputesDims.decreaseAt (hD : ComputesDims D) (j : Fin 3) :
    ComputesDims (fun x => PC.decreaseAt (D x) j) := by
  intro l
  by_cases e : l = j
  · subst l
    exact (hD.nextDim j).congr (fun x => by simp [PC.decreaseAt])
  exact (hD l).congr (fun x => by simp [PC.decreaseAt,e])

theorem ComputesDims.decreaseAtIndex (hD : ComputesDims D)
    (hk : ComputesNat (fun x => (k x).val)) :
    ComputesDims (fun x => PC.decreaseAt (D x) (k x)) :=
  fun j => hk.fin3 (fun l x => unary (PC.decreaseAt (D x) l j)) (fun l => hD.decreaseAt l j)

theorem ComputesDims.decreaseLargest (hD : ComputesDims D) :
    ComputesDims (fun x => PC.decreaseAt (D x) (PC.largest (D x))) :=
  hD.decreaseAtIndex hD.largest

/-- Even on arbitrary inputs the compression guard always succeeds. -/
lemma decreaseAt_le (d : TensorDims) (j : Fin 3) : PC.decreaseAt d j ≤ d := by
  intro i
  by_cases e : i = j
  · subst i
    rw [PC.decreaseAt,Function.update_self,PC.nextDim]
    split
    · next ne => exact ((mem_candidates _ _ _).mp (max'_mem _ ne)).1.le
    exact le_rfl
  rw [PC.decreaseAt,Function.update_of_ne e]

def stepSizes (s : ℕ) (d : TensorDims) : TensorDims :=
  if PC.gapBound s < d (PC.largest d) then PC.decreaseAt d (PC.largest d) else d

lemma stepSizes_le (s : ℕ) (d : TensorDims) : stepSizes s d ≤ d := by
  unfold stepSizes
  split
  · exact decreaseAt_le _ _
  exact le_rfl

lemma stepDown_sizes {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
    (S : PC.System ι κ α) (x : PC.Input α) :
    (PC.stepDown S x).sizes = stepSizes (Fintype.card ι + Fintype.card κ) x.sizes := by
  simp only [PC.stepDown,stepSizes,dif_pos (decreaseAt_le _ _)]
  split <;> rfl

theorem ComputesDims.ifLarge (hD : ComputesDims D) (hs : ComputesNat s)
    {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => if PC.gapBound (s x) < D x (PC.largest (D x)) then u x else v x) :=
  hs.gapBound.ifLt (hD.get hD.largest) hu hv

theorem ComputesDims.stepSizes (hD : ComputesDims D) (hs : ComputesNat s) :
    ComputesDims (fun x => Poly.stepSizes (s x) (D x)) := by
  intro j
  apply (hD.ifLarge hs (hD.decreaseLargest j).bits (hD j).bits).congr
  intro x
  simp only [Poly.stepSizes,ite_apply,apply_ite unary]

end Rigidity.E3.Poly
