import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinaryAdd

/-! Shift-and-add multiplication, scanning one operand from high to low.
Each partial product fits in the sum of the input bit lengths. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def mulStep (b : Bool) (acc v : Word) : Word :=
  if b then add (false :: acc) v else highStep false acc

theorem mulStep_spec (b : Bool) (u v : Word) :
    mulStep b (mul u v) v = mul (b :: u) v := by
  cases b
  · change highStep false (value u * value v).bits = (Nat.bit false (value u) * value v).bits
    rw [highStep_bits,Nat.bit_false]
    simp [Nat.mul_assoc]
  change add (false :: mul u v) v = mul (true :: u) v
  unfold add
  rw [value_cons,value_mul]
  unfold mul
  rw [value_cons]
  congr 1
  simp only [Bool.toNat_true,Bool.toNat_false]
  ring

theorem mul_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => mul (u x) (v x)) := by
  obtain ⟨p,hp⟩ := hu.length
  obtain ⟨q,hq⟩ := hv.length
  let step := fun b (z : Args (m+1)) => mulStep b (z 0) (v (Fin.tail z))
  have hi : Computes (fun x => mul [] (v x)) := (const []).congr (by simp [mul])
  have hs : ∀ b, Computes (step b) := by
    intro b
    cases b
    · exact highStep_computes (proj 0) false
    exact add_computes ((proj 0).prefix false) hv.weaken
  refine foldR hu (fun x w => mul w (v x)) step hi hs (p+q) ?_ ?_
  · intro x w h
    rw [eval_add]
    exact (mul_length _ _).trans (Nat.add_le_add (h.trans (hp x)) (hq x))
  intro x b w
  simp only [step,Fin.cons_zero,Fin.tail_cons,mulStep_spec]

/-- Boolean comparison results are always singletons. -/
def ltBit (u v : Word) : Word := [decide (value u < value v)]
def leBit (u v : Word) : Word := [decide (value u ≤ value v)]
def eqBit (u v : Word) : Word := [decide (value u = value v)]

theorem ltBit_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => ltBit (u x) (v x)) := by
  apply (ifLt hu hv (const [true]) (const [false])).congr
  intro x
  unfold ltBit
  split <;> simp_all only [decide_true,decide_false]

theorem leBit_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => leBit (u x) (v x)) := by
  apply (ifLe hu hv (const [true]) (const [false])).congr
  intro x
  unfold leBit
  split <;> simp_all only [decide_true,decide_false]

theorem eqBit_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => eqBit (u x) (v x)) := by
  apply (ifEq hu hv (const [true]) (const [false])).congr
  intro x
  unfold eqBit
  split <;> simp_all only [decide_true,decide_false]

/-- The canonical natural-number representation of strict comparison. -/
def less (u v : Word) := normalize (ltBit u v)

theorem less_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => less (u x) (v x)) := normalize_computes (ltBit_computes hu hv)

theorem canonical_less (u v : Word) : Canonical (less u v) := canonical_normalize _

theorem less_length (u v : Word) : (less u v).length ≤ 1 := normalize_length (ltBit u v)

theorem value_less (u v : Word) : value (less u v) = if value u < value v then 1 else 0 := by
  by_cases h : value u < value v <;> simp [less,ltBit,h,value_cons]

end Binary
end Rigidity.E3.Poly
