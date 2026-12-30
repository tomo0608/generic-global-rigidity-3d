import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinaryValue

/-! Ripple carry and ripple borrow share a fixed control routine. Each
round reads the next pair of input bits with zero extension. The first
bit of the accumulator is the carry or borrow, followed by the result
bits already emitted in low-to-high order. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def digit (u : Word) (i : ℕ) := low (u.drop i)

def flag (borrow a b c : Bool) : Bool :=
  if borrow then decide (a.toNat < b.toNat + c.toNat)
  else decide (2 ≤ a.toNat + b.toNat + c.toNat)

def outBit (a b c : Bool) := (a ^^ b) ^^ c

def advance (borrow a b : Bool) (s : Word) : Word :=
  flag borrow a b (low s) :: (s.tail ++ [outBit a b (low s)])

def state (borrow : Bool) (u v : Word) : ℕ → Word
  | 0 => [false]
  | i+1 => advance borrow (digit u i) (digit v i) (state borrow u v i)

theorem value_take_succ (u : Word) (i : ℕ) :
    value (u.take (i+1)) = value (u.take i) + 2^i * (digit u i).toNat := by
  by_cases lt : i < u.length
  · rw [List.take_succ_eq_append_getElem lt,value_append,List.length_take,min_eq_left lt.le]
    simp [digit,low,List.head?_drop,List.getElem?_eq_getElem lt,value_cons]
  have le : u.length ≤ i := by omega
  simp [List.take_of_length_le le,List.take_of_length_le (show u.length ≤ i+1 by omega),
    digit,List.drop_eq_nil_iff.mpr le,low]

theorem state_length (borrow : Bool) (u v : Word) (i : ℕ) :
    (state borrow u v i).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [state,advance,ih]

@[simp] theorem result_length (borrow : Bool) (u v : Word) (i : ℕ) :
    (state borrow u v i).tail.length = i := by simp [state_length]

theorem advance_computes {s : Args m → Word} (hs : Computes s) (borrow a b : Bool) :
    Computes (fun x => advance borrow a b (s x)) := by
  exact byBit hs (fun c x => flag borrow a b c :: ((s x).tail ++ [outBit a b c]))
    (fun c => (hs.tail.append (const _)).prefix _)

theorem step_computes {u v s : Args m → Word} (hu : Computes u) (hv : Computes v)
    (hs : Computes s) (borrow : Bool) :
    Computes (fun x => advance borrow (low (u x)) (low (v x)) (s x)) := by
  refine byBit hu (fun a x => advance borrow a (low (v x)) (s x)) ?_
  exact fun a => byBit hv (fun b x => advance borrow a b (s x))
    (fun b => advance_computes hs borrow a b)

theorem state_computes {u v w : Args m → Word} (hu : Computes u) (hv : Computes v)
    (hw : Computes w) (borrow : Bool) :
    Computes (fun x => state borrow (u x) (v x) (w x).length) := by
  obtain ⟨p,hp⟩ := hw.length
  have hs := step_computes (hu.weaken.weaken.drop (proj 0)) (hv.weaken.weaken.drop (proj 0))
    (proj (Fin.succ 0)) borrow
  refine hw.recIndex (fun x => state borrow (u x) (v x)) (const [false]) hs (p+1) ?_ ?_
  · intro x i le
    rw [state_length,eval_add,eval_one]
    exact Nat.add_le_add_right (le.trans (hp x)) _
  intro x i _
  simp only [Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,List.length_replicate]
  rfl

theorem result_succ (borrow : Bool) (u v : Word) (i : ℕ) :
    value (state borrow u v (i+1)).tail = value (state borrow u v i).tail +
      2^i * (outBit (digit u i) (digit v i) (low (state borrow u v i))).toNat := by
  rw [state,advance,List.tail_cons,value_append,result_length]
  simp [value_cons]

theorem flag_succ (borrow : Bool) (u v : Word) (i : ℕ) :
    low (state borrow u v (i+1)) =
      flag borrow (digit u i) (digit v i) (low (state borrow u v i)) := rfl

end Binary
end Rigidity.E3.Poly
