import Rigidity.Euclidean3.Complexity.Tensors.PolyTensorDefs
import Rigidity.Euclidean3.Complexity.Programs.PolyStack

/-! Three independently sized families of square tables. Each family
gets a rectangular stack, and two nested word pairs keep the three
variable-length stacks in one accumulator. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def cutTriple (a : ℕ) (d : TensorDims) (M : Triple) : Triple :=
  fun k => cutTables a (d k) (d k) (M k)

def tripleBlock (a : ℕ) (d : TensorDims) (M : Triple) (k : Fin 3) : Word :=
  encodeMatrix (a * d k) (d k) (stack (d k) (M k))

def encodeTriple (a : ℕ) (d : TensorDims) (M : Triple) : Word :=
  joinWords (tripleBlock a d M 0) (joinWords (tripleBlock a d M 1) (tripleBlock a d M 2))

def tripleField (w : Word) : Fin 3 → Word :=
  ![leftWord w,leftWord (rightWord w),rightWord (rightWord w)]

def decodeTriple (d : TensorDims) (w : Word) : Triple :=
  fun k => unstack (d k) (entry (tripleField w k))

@[simp] theorem tripleField_encode (a : ℕ) (d : TensorDims) (M : Triple) (k : Fin 3) :
    tripleField (encodeTriple a d M) k = tripleBlock a d M k := by
  fin_cases k <;> simp [tripleField,encodeTriple]

theorem decodeTriple_encode {a l i j : ℕ} {d : TensorDims} (M : Triple) (k : Fin 3)
    (hl : l < a) (hi : i < d k) (hj : j < d k) :
    decodeTriple d (encodeTriple a d M) k l i j = M k l i j := by
  rw [decodeTriple,tripleField_encode,tripleBlock,unstack_entry_encode _ hl hi hj]

@[simp] theorem cut_decodeTriple_encode (a : ℕ) (d : TensorDims) (M : Triple) :
    cutTriple a d (decodeTriple d (encodeTriple a d M)) = cutTriple a d M := by
  funext k
  rw [cutTriple,decodeTriple,tripleField_encode,tripleBlock,cut_unstack_entry]
  rfl

theorem encodeTriple_congr {a : ℕ} {d : TensorDims} {M N : Triple}
    (h : ∀ k l, l < a → ∀ i, i < d k → ∀ j, j < d k → M k l i j = N k l i j) :
    encodeTriple a d M = encodeTriple a d N := by
  have e (k) : tripleBlock a d M k = tripleBlock a d N k := by
    apply encodeMatrix_congr
    intro t ht j hj
    obtain ⟨hl,hi⟩ := stack_row_bounds ht
    exact h k _ hl _ hi _ hj
  rw [encodeTriple,encodeTriple,e,e,e]

@[simp] theorem encodeTriple_cut (a : ℕ) (d : TensorDims) (M : Triple) :
    encodeTriple a d (cutTriple a d M) = encodeTriple a d M :=
  encodeTriple_congr (fun _ _ hl _ hi _ hj => if_pos ⟨hl,hi,hj⟩)

variable {M : Args m → Triple} {w : Args m → Word} {a : Args m → ℕ} {d : Args m → TensorDims}

theorem ComputesTriple.cut (hm : ComputesTriple M) (ha : ComputesNat a) (hd : ComputesDims d) :
    ComputesTriple (fun x => cutTriple (a x) (d x) (M x)) :=
  fun k => (hm k).cut ha (hd k) (hd k)

theorem ComputesTriple.bits (hm : ComputesTriple M) (ha : ComputesNat a) (hd : ComputesDims d) :
    Computes (fun x => encodeTriple (a x) (d x) (M x)) := by
  have h (k) : Computes (fun x => tripleBlock (a x) (d x) (M x) k) :=
    (((hm k).stack (hd k)).matrix (ha.mul (hd k)) (hd k)).bits
  exact (h 0).joinWords ((h 1).joinWords (h 2))

theorem Computes.decodeTriple (hw : Computes w) (hd : ComputesDims d) :
    ComputesTriple (fun x => Poly.decodeTriple (d x) (w x)) := by
  intro k
  have h : Computes (fun x => tripleField (w x) k) := by
    fin_cases k
    · exact hw.leftWord
    · exact hw.rightWord.leftWord
    · exact hw.rightWord.rightWord
  exact h.table.unstack (hd k)

theorem ComputesTriple.height (hm : ComputesTriple M) (ha : ComputesNat a) (hd : ComputesDims d) :
    ∃ p : Polynomial ℕ, ∀ x k l, l < a x → ∀ i, i < d x k → ∀ j, j < d x k →
      ratHeight (M x k l i j) ≤ p.eval (size x) := by
  choose p hp using fun k => (hm k).height ha (hd k) (hd k)
  refine ⟨∑ k, p k,?_⟩
  intro x k l hl i hi j hj
  rw [eval_finset_sum]
  exact (hp k x l hl i hi j hj).trans
    (Finset.single_le_sum (f := fun t => (p t).eval (size x))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))

end Rigidity.E3.Poly
