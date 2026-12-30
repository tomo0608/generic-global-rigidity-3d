import Rigidity.Euclidean3.Complexity.Tensors.PolyDimsIter
import Rigidity.Euclidean3.Complexity.Tensors.PolySplitIndex
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCBounded

/-! Pad each of the three substitutions independently. Quotients identify
the repeated diagonal blocks, and remainders recover their local indices.
A final partial copy is truncated to the target square. -/
open Finset
namespace Rigidity.E3.Poly

def padTable (n e : ℕ) (B : Table) : Table :=
  trim e e fun i j =>
    if 0 < n then
      if i/n = j/n then B (i%n) (j%n) else 0
    else 0

def padTriple (d e : TensorDims) (M : Triple) : Triple :=
  fun k l => padTable (d k) (e k) (M k l)

section Complexity
variable {m : ℕ} {n e r : Args m → ℕ} {D E : Args m → TensorDims}
  {B : Args m → Table} {M : Args m → Triple}

theorem computes_padTable (hn : ComputesNat n) (he : ComputesNat e) (hb : ComputesTable B) :
    ComputesTable (fun x => padTable (n x) (e x) (B x)) := by
  have i := (proj (Fin.succ (0 : Fin (m+1)))).natLength
  have j := (proj (0 : Fin (m+2))).natLength
  have s := hn.weaken.weaken
  have t := he.weaken.weaken
  have zero := (ComputesRat.const (m := m+2) 0).bits
  have read := hb.weaken.weaken.get (i.mod s) (j.mod s)
  have block := (i.div s).ifEq (j.div s) read.bits zero
  have test := i.ifLt t (j.ifLt t ((ComputesNat.const 0).ifLt s block zero) zero) zero
  unfold ComputesTable ComputesRat
  apply test.congr
  intro x
  simp only [padTable,trim,ite_and,apply_ite encodeRat]

theorem computes_padTriple (hd : ComputesDims D) (he : ComputesDims E) (hm : ComputesTriple M) :
    ComputesTriple (fun x => padTriple (D x) (E x) (M x)) :=
  fun k => computes_padTable (hd k).weaken (he k).weaken (hm k)

theorem computes_shapePad (hd : ComputesDims D) (hr : ComputesNat r) (hm : ComputesTriple M) :
    ComputesTriple (fun x => padTriple (D x) (PC.shape (D x) (r x)) (M x)) :=
  computes_padTriple hd (hd.shape hr) hm

end Complexity

theorem tablePoint_pad (a : ℕ) (d e : TensorDims) (M : Triple) :
    tablePoint a e (padTriple d e M) = PC.padPoint d e (tablePoint a d M) := by
  funext k l
  ext i j
  by_cases h : 0 < d k <;>
    simp [tablePoint,padTriple,padTable,trim,toMatrix,PC.padPoint,PC.padBlock,i.isLt,j.isLt,h]

theorem tablePoint_compress (a : ℕ) {d e : TensorDims} (h : e ≤ d) (M : Triple) :
    tablePoint a e M = PC.compress h (tablePoint a d M) := rfl

/-- Padding preserves the original height bound, including zeros in
empty or off-diagonal blocks. -/
theorem padTriple_height {a h : ℕ} (d e : TensorDims) (M : Triple) (zero : ratHeight 0 ≤ h)
    (bound : ∀ k l, l < a → ∀ i, i < d k → ∀ j, j < d k → ratHeight (M k l i j) ≤ h)
    (k : Fin 3) (l : ℕ) (hl : l < a) (i j : ℕ) :
    ratHeight (padTriple d e M k l i j) ≤ h := by
  simp only [padTriple,padTable,trim]
  split_ifs with _ pos _
  · exact bound k l hl _ (Nat.mod_lt i pos) _ (Nat.mod_lt j pos)
  all_goals exact zero

variable {r c a : ℕ}

/-- Strict normalized rank improvement persists after changing the
dimensions to three consecutive, pairwise coprime sizes. -/
theorem padTriple_gain (S : PC.System (Fin r) (Fin c) (Fin a)) (d : TensorDims) (M : Triple)
    (n : ℕ) (h : n * Block.volume d < (S.eval (tablePoint a d M)).rank) :
    n * Block.volume (PC.shape d n) <
      (S.eval (tablePoint a (PC.shape d n) (padTriple d (PC.shape d n) M))).rank := by
  have pos := PC.positive_sizes S h
  rw [tablePoint_pad]
  exact (PC.shape_density pos h).trans_le (PC.pad_rank S _ _ _ pos)

theorem tensorScore_tablePoint (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) :
    tensorScore r c a d B A M = ((tableSystem r c a B A).eval (tablePoint a d M)).rank :=
  tensorScore_eq _ _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem padTriple_score (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) (n : ℕ)
    (h : n * tensorSize d < tensorScore r c a d B A M) :
    n * tensorSize (PC.shape d n) <
      tensorScore r c a (PC.shape d n) B A (padTriple d (PC.shape d n) M) := by
  rw [tensorScore_tablePoint,tensorSize_card] at h ⊢
  exact padTriple_gain _ d M n h

end Rigidity.E3.Poly
