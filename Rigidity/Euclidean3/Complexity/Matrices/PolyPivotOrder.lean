import Rigidity.Euclidean3.Complexity.Programs.PolySearchBest
import Rigidity.Euclidean3.Complexity.Arithmetic.PolyUnaryOps

/-! A nondecreasing prefix count with increments zero or one determines
a permutation. First list the positions of its increases in input order,
then the other positions. Each query performs a bounded score search. -/
namespace Rigidity.E3.Poly.PivotOrder
variable {r i j n : ℕ} {f : ℕ → ℕ}

def Stair (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ ∀ n, f n ≤ f (n+1) ∧ f (n+1) ≤ f n + 1

lemma Stair.mono (h : Stair f) : Monotone f :=
  monotone_nat_of_le_succ (fun n => (h.2 n).1)

lemma Stair.le (h : Stair f) (n : ℕ) : f n ≤ n := by
  induction n with
  | zero => exact h.1.le
  | succ n ih => exact (h.2 n).2.trans (Nat.succ_le_succ ih)

def complement (f : ℕ → ℕ) (n : ℕ) := n - f n

lemma Stair.compl (h : Stair f) : Stair (complement f) := by
  refine ⟨Nat.zero_sub _, fun n => ?_⟩
  have p := h.2 n
  unfold complement
  omega

def pick (r : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  (PC.bestThrough (fun n => if f n < i+1 then n+1 else 0) r).1

lemma pick_spec (h : Stair f) (hi : i < f r) :
    pick r f i < r ∧ f (pick r f i) = i ∧ f (pick r f i + 1) = i+1 := by
  let s := fun n => if f n < i+1 then n+1 else 0
  let t := pick r f i
  have spec := PC.bestThrough_spec s r
  have le : t ≤ r := spec.1
  have max (n : ℕ) (hn : n ≤ r) : s n ≤ s t := (spec.2.2 n hn).trans_eq spec.2.1
  have ok : f t < i+1 := by
    have p := max 0 (Nat.zero_le _)
    by_contra bad
    simp [s,bad,h.1] at p
  have lt : t < r := lt_of_le_of_ne le (by intro e; rw [e] at ok; omega)
  have next : i+1 ≤ f (t+1) := by
    have p := max (t+1) lt
    by_contra! bad
    simp only [s, if_pos bad, if_pos ok] at p
    omega
  change t < r ∧ f t = i ∧ f (t+1) = i+1
  have step := h.2 t
  omega

lemma pick_step (h : Stair f) (hn : n < r) (up : f n < f (n+1)) :
    pick r f (f n) = n := by
  have hi := up.trans_le (h.mono hn)
  obtain ⟨_,a,b⟩ := pick_spec h hi
  rcases lt_trichotomy (pick r f (f n)) n with l|e|g
  · have le := h.mono (Nat.succ_le_of_lt l)
    rw [Nat.succ_eq_add_one] at le
    omega
  · exact e
  have le := h.mono (Nat.succ_le_of_lt g)
  rw [Nat.succ_eq_add_one] at le
  omega

def order (r : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < f r then pick r f i else pick r (complement f) (i - f r)

lemma order_lt (h : Stair f) (hi : i < r) : order r f i < r := by
  unfold order
  split
  · next lt => exact (pick_spec h lt).1
  next ge =>
    exact (pick_spec h.compl (r := r) (i := i - f r) (by unfold complement; omega)).1

lemma order_code (h : Stair f) (hi : i < r) :
    let t := order r f i
    (if f t < f (t+1) then f t else f r + (t - f t)) = i := by
  dsimp only [order]
  split
  · next lt =>
      obtain ⟨_,a,b⟩ := pick_spec h lt
      rw [a,b,if_pos (Nat.lt_succ_self _)]
  next ge =>
    obtain ⟨_,a,b⟩ := pick_spec h.compl (r := r) (i := i - f r) (by unfold complement; omega)
    have le := h.le (pick r (complement f) (i - f r))
    unfold complement at *
    split <;> omega

noncomputable def perm (r : ℕ) (h : Stair f) : Equiv.Perm (Fin r) :=
  let g : Fin r → Fin r := fun i => ⟨order r f i,order_lt h i.isLt⟩
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp (by
    intro i j e
    have eq : order r f i = order r f j := congrArg Fin.val e
    have a := order_code h i.isLt
    rw [eq] at a
    exact Fin.ext (a.symm.trans (order_code h j.isLt))))

variable {m : ℕ} {F : Args m → ℕ → ℕ} {R I : Args m → ℕ}

theorem computes_pick (hr : ComputesNat R)
    (hf : ComputesNat (fun z : Args (m+1) => F (Fin.tail z) (z 0).length)) (hi : ComputesNat I) :
    ComputesNat (fun x => pick (R x) (F x) (I x)) := by
  unfold pick
  apply hr.bestThrough
  apply (hf.ifLt (hi.weaken.add (.const 1)) ((proj 0).natLength.add (.const 1)).bits
    (ComputesNat.const 0).bits).congr
  intro x
  simp only [apply_ite unary]

theorem computes_order (hr : ComputesNat R)
    (hf : ComputesNat (fun z : Args (m+1) => F (Fin.tail z) (z 0).length)) (hi : ComputesNat I) :
    ComputesNat (fun x => order (R x) (F x) (I x)) := by
  have count := hf.atIndex (p := F) hr
  have inc := computes_pick (F := F) hr hf hi
  have flat := computes_pick (F := fun x => complement (F x)) hr ((proj 0).natLength.sub hf)
    (hi.sub count)
  apply (hi.ifLt count inc.bits flat.bits).congr
  intro x
  simp only [order,apply_ite unary]

end Rigidity.E3.Poly.PivotOrder
