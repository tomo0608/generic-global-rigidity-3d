import Rigidity.Euclidean3.Complexity.MachineCleanup

/-! A stack routine has finite control and can be linked into a larger
program. Input stacks may coincide. A routine writes to a separate empty
stack, restores its scratch area, and leaves all other stacks unchanged. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

abbrev Word := List Bool
abbrev Args (m : ℕ) := Fin m → Word

def size (x : Args m) := ∑ i, (x i).length

lemma size_le (x : Args m) (i : Fin m) : (x i).length ≤ size x :=
  single_le_sum (f := fun j => (x j).length) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma mono (p : Polynomial ℕ) {i j : ℕ} (le : i ≤ j) : p.eval i ≤ p.eval j := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simpa only [eval_add] using Nat.add_le_add a b
  | monomial n a =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

structure Block (K : Type) where
  {Label : Type}
  [finite : Fintype Label]
  start : Label
  code : Label → Instr K Label

attribute [instance] Block.finite

def Block.program (B : Block K) (i o : K) : Program K B.Label :=
  ⟨i,o,B.start,B.code⟩

def Block.seq (A B : Block K) : Block K where
  Label := A.Label ⊕ B.Label
  start := .inl A.start
  code
    | .inl i => (A.code i).link Sum.inl (some (.inr B.start))
    | .inr j => (B.code j).link Sum.inr none

def skip (K : Type) : Block K := ⟨(),fun _ => .halt⟩
def push (k : K) (b : Bool) : Block K :=
  ⟨false,fun j : Bool => if j then .halt else .push k b true⟩
def pop (k : K) : Block K :=
  ⟨false,fun j : Bool => if j then .halt else .pop k (fun _ => true)⟩

variable [DecidableEq K] {A B : Block K} {s y z : Stacks K} {t u : ℕ}

def Run (A : Block K) (t : ℕ) (s y : Stacks K) : Prop :=
  ∃ r ≤ t, Exec A.code r (some A.start) s none y

lemma Run.mono (a : Run A t s y) (tu : t ≤ u) : Run A u s y := by
  obtain ⟨r,hr,e⟩ := a
  exact ⟨r,hr.trans tu,e⟩

lemma Run.seq (a : Run A t s y) (b : Run B u y z) : Run (A.seq B) (t+u) s z := by
  obtain ⟨r,hr,e⟩ := a
  obtain ⟨l,hl,h⟩ := b
  have x := e.link (dest := (A.seq B).code) Sum.inl (some (.inr B.start)) (fun _ => rfl)
  have w := h.link (dest := (A.seq B).code) Sum.inr none (fun _ => rfl)
  exact ⟨r+l,Nat.add_le_add hr hl,x.trans w⟩

lemma Run.height (a : Run A t s y) (k : K) : (y k).length ≤ (s k).length + t := by
  obtain ⟨r,hr,e⟩ := a
  exact (e.height k).trans (Nat.add_le_add_left hr _)

lemma run_skip (s : Stacks K) : Run (skip K) 1 s s := ⟨1,le_rfl,rfl⟩

lemma run_push (s : Stacks K) (k : K) (b : Bool) :
    Run (push k b) 2 s (Function.update s k (b :: s k)) := ⟨2,le_rfl,rfl⟩

lemma run_pop (s : Stacks K) (k : K) :
    Run (pop k) 2 s (Function.update s k (s k).tail) := ⟨2,le_rfl,rfl⟩

structure Layout (a : Fin m → K) (o : K) (R : Finset K) : Prop where
  out : ∀ i, a i ≠ o
  input : ∀ i, a i ∉ R
  fresh : o ∉ R

def Ready (o : K) (R : Finset K) (s : Stacks K) : Prop := s o = [] ∧ ∀ i ∈ R, s i = []

def read (a : Fin m → K) (s : Stacks K) : Args m := fun i => s (a i)

/-- A fixed number of work stacks and a single polynomial suffice for
all layouts. In particular the block is chosen before the input. -/
def Costed (f : Args m → Word) (k : ℕ) (b : Polynomial ℕ) : Prop :=
  ∀ {K : Type} [DecidableEq K] [Fintype K] (a : Fin m → K) (o : K) (R : Finset K),
    Layout a o R → k ≤ R.card → ∃ A : Block K, ∀ s : Stacks K, Ready o R s →
      Run A (b.eval (size (read a s))) s (Function.update s o (f (read a s)))

def Computes (f : Args m → Word) : Prop := ∃ k b, Costed f k b

variable {f : Args m → Word} {k : ℕ} {b : Polynomial ℕ}

theorem Computes.unary {f : Args 1 → Word} (h : Computes f) :
    Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding (fun x => f (fun _ => x))) := by
  obtain ⟨k,b,c⟩ := h
  let K := Option (Option (Fin k))
  let a : Fin 1 → K := fun _ => none
  let o : K := some none
  let R : Finset K := univ.image (fun i : Fin k => some (some i))
  have lay : Layout a o R := by
    constructor <;> simp [a,o,R,K]
  have cap : k ≤ R.card := by
    rw [show R = _ from rfl,card_image_of_injective _ (by intro i j h; cases h; rfl)]
    simp
  obtain ⟨A,g⟩ := c a o R lay cap
  apply Machine.sound_output (A.program none o) _ b
  intro xs
  let s : Stacks K := single none xs
  have ready : Ready o R s := by simp [Ready,s,single,o,R]
  have eq : read a s = fun _ => xs := by funext i; simp [read,a,s]
  obtain ⟨t,ht,e⟩ := g s ready
  rw [eq] at ht e
  rw [Program.eval_iff]
  exact ⟨t,by simpa [size] using ht,_,e,Function.update_self _ _ _⟩

end Rigidity.E3.Poly
