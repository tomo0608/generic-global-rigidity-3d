import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinaryFold

/-! The least significant bit comes first. Zero is the empty word.
Reading a word is total, including words with redundant high zeros. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def value : Word → ℕ
  | [] => 0
  | b :: w => Nat.bit b (value w)

def normalize (w : Word) : Word := (value w).bits

def Canonical (w : Word) : Prop := normalize w = w

@[simp] theorem value_nil : value [] = 0 := rfl

theorem value_cons (b : Bool) (w : Word) : value (b :: w) = 2 * value w + b.toNat :=
  Nat.bit_val _ _

@[simp] theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | z => simp
  | f b n h ih =>
    rw [Nat.bits_append_bit n b h,value,ih]

theorem value_append (u v : Word) :
    value (u ++ v) = value u + 2^u.length * value v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append,value_cons,value_cons,ih,List.length_cons,pow_succ]
    ring

theorem value_lt (w : Word) : value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [value_cons,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem bits_length_le {n k : ℕ} (h : n < 2^k) : n.bits.length ≤ k := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact h

@[simp] theorem value_normalize (w : Word) : value (normalize w) = value w := value_bits _

theorem canonical_bits (n : ℕ) : Canonical n.bits := by simp [Canonical,normalize]

theorem canonical_normalize (w : Word) : Canonical (normalize w) := canonical_bits _

theorem normalize_length (w : Word) : (normalize w).length ≤ w.length :=
  bits_length_le (value_lt w)

theorem Canonical.unique {u v : Word} (hu : Canonical u) (hv : Canonical v)
    (eq : value u = value v) : u = v := hu.symm.trans ((congrArg Nat.bits eq).trans hv)

theorem Canonical.last {w : Word} (h : Canonical w) : w = [] ∨ w.getLast? = some true := by
  suffices ∀ n : ℕ, n.bits = [] ∨ n.bits.getLast? = some true by
    rw [← show normalize w = w from h]
    exact this _
  intro n
  induction n using Nat.binaryRec' with
  | z => exact Or.inl Nat.zero_bits
  | f b n ne ih =>
    rw [Nat.bits_append_bit n b ne]
    right
    by_cases z : n = 0
    · simp [z,ne z]
    have nn : n.bits ≠ [] := fun e => z (by simpa using congrArg value e)
    have last := ih.resolve_left nn
    cases e : n.bits with
    | nil => contradiction
    | cons a xs => simpa [e] using last

def highStep (b : Bool) (w : Word) : Word :=
  if b then true :: w else if w = [] then [] else false :: w

lemma highStep_bits (b : Bool) (n : ℕ) :
    highStep b n.bits = (Nat.bit b n).bits := by
  cases b
  · by_cases z : n = 0
    · subst n; simp [highStep,Nat.bit_false]
    have nz : n.bits ≠ [] := fun e => z (by simpa using congrArg value e)
    simp [highStep,nz,Nat.bit_false,z]
  simp [highStep,Nat.bit_true]

theorem highStep_computes {u : Args m → Word} (hu : Computes u) (b : Bool) :
    Computes (fun x => highStep b (u x)) := by
  cases b
  · exact hu.ifEmpty (const []) (hu.prefix false)
  exact hu.prefix true

theorem normalize_computes {u : Args m → Word} (hu : Computes u) :
    Computes (fun x => normalize (u x)) := by
  obtain ⟨p,hp⟩ := hu.length
  refine foldR hu (fun _ w => normalize w) (fun b z => highStep b (z 0))
    (const (normalize [])) (fun b => highStep_computes (proj 0) b) p ?_ ?_
  · exact fun x v hv => (normalize_length v).trans (hv.trans (hp x))
  exact fun _ b v => highStep_bits b (value v)

end Binary
end Rigidity.E3.Poly
