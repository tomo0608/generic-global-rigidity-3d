import Rigidity.Euclidean3.Complexity.Tensors.PolyRoundTriple
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open Function

/-- Level n starts with a substitution padded to the three dimensions d.
The first pass also rounds, so all stored entries are bounded even when
the initial rational values are large. -/
def reduceSeries (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : ℕ → Triple
  | 0 => roundTriple r c a d B A M
  | n+1 => roundTriple r c a ((stepSizes (r+c))^[n+1] d) B A
      (cutTriple a d (reduceSeries r c a d B A M n))

variable {a : ℕ} {d e : TensorDims} {B : Table} {A M : Triple}

theorem cutTriple_larger (h : e ≤ d) (a : ℕ) (M : Triple) :
    cutTriple a d (cutTriple a e M) = cutTriple a e M := by
  funext k l i j
  simp only [cutTriple,cutTables]
  split
  · rfl
  next h' =>
    rw [if_neg (fun p => h' ⟨p.1,p.2.1.trans_le (h k),p.2.2.trans_le (h k)⟩)]

theorem roundTriple_cut (a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) :
    cutTriple a d (roundTriple r c a d B A M) = roundTriple r c a d B A M :=
  (iterPass_data _ _ _ _ _ _ _ _).1

theorem reduceSeries_cut (n : ℕ) :
    cutTriple a d (reduceSeries r c a d B A M n) = reduceSeries r c a d B A M n := by
  cases n with
  | zero => exact roundTriple_cut _ _ _ _ _
  | succ n =>
    rw [reduceSeries]
    exact (congrArg (cutTriple a d) (roundTriple_cut ..).symm).trans
      ((cutTriple_larger (iter_stepSizes_le _ _ _) _ _).trans (roundTriple_cut ..))

theorem tensorSize_mono (h : e ≤ d) : tensorSize e ≤ tensorSize d :=
  Nat.mul_le_mul (Nat.mul_le_mul (h 0) (h 1)) (h 2)

theorem reduceSeries_bound (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) (n : ℕ) :
    SmallTriple (c * tensorSize ((stepSizes (r+c))^[n] d)) (reduceSeries r c a d B A M n) := by
  cases n <;> rw [reduceSeries] <;> exact roundTriple_bound _ _ _ _ _ _ _

structure GoodTriple (r c a s : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : Prop where
  pos : ∀ j, 0 < d j
  cop : Pairwise fun i j => Nat.Coprime (d i) (d j)
  high : s * tensorSize d ≤ tensorScore r c a d B A M

variable {s : ℕ}

theorem GoodTriple.shrink (g : GoodTriple r c a (s+1) d B A M) :
    let e := stepSizes (r+c) d
    GoodTriple r c a (s+1) e B A (roundTriple r c a e B A M) := by
  dsimp only [stepSizes]
  split
  · next large =>
      obtain ⟨le,p,cop,same,cost,_,_⟩ :=
        PC.decreaseAt_spec _ g.pos g.cop large (PC.le_largest _)
      refine ⟨p,cop,roundTriple_gain p cop ?_⟩
      have hi := g.high
      rw [tensorScore_tablePoint,tensorSize_card] at hi ⊢
      have cost' : (Fintype.card (Fin r) + Fintype.card (Fin c) + 1) *
          (d (PC.largest d) - PC.decreaseAt d (PC.largest d) (PC.largest d)) < d (PC.largest d) :=
        by simpa using cost
      rw [tablePoint_compress a le]
      exact PC.compress_keep _ le _ _ g.pos same cost' (Nat.succ_pos s) hi
  exact ⟨g.pos,g.cop,g.high.trans (roundTriple_spec g.pos g.cop).1⟩

theorem reduceSeries_good (pos : ∀ k, 0 < d k)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j))
    (gain : s * tensorSize d < tensorScore r c a d B A M) (n : ℕ) :
    GoodTriple r c a (s+1) ((stepSizes (r+c))^[n] d) B A (reduceSeries r c a d B A M n) := by
  induction n with
  | zero => exact ⟨pos,cop,roundTriple_gain pos cop gain⟩
  | succ n ih =>
    rw [reduceSeries,reduceSeries_cut,iterate_succ_apply']
    exact ih.shrink


theorem reduceSeries_small (pos : ∀ k, 0 < d k)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j))
    (gain : s * tensorSize d < tensorScore r c a d B A M) (k : Fin 3) :
    (stepSizes (r+c))^[tensorSize d] d k ≤ PC.gapBound (r+c) := by
  let S := tableSystem r c a B A
  let x : PC.Input (Fin a) := ⟨d,tablePoint a d (roundTriple r c a d B A M)⟩
  have h : PC.Good S (s+1) x := by
    refine ⟨pos,cop,?_⟩
    have e := roundTriple_gain pos cop gain
    rw [tensorScore_tablePoint,tensorSize_card] at e
    exact e
  have small := (PC.shrink_spec S h (tensorSize d) (by rw [tensorSize_card])).2 k
  rw [iter_stepDown_sizes,Fintype.card_fin,Fintype.card_fin] at small
  exact small

end Rigidity.E3.Poly
