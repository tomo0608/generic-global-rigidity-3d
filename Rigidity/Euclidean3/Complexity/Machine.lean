import Rigidity.Euclidean3.Complexity.Complexity

/-! A deterministic binary stack machine for the bit complexity argument.
The head of a list is the top of the stack. Each instruction, including
the halt instruction, costs one step. Running past a halt fails. -/
namespace Rigidity.E3.Machine

abbrev Stacks (K : Type) := K → List Bool
abbrev State (K L : Type) := Option L × Stacks K

inductive Instr (K L : Type) where
  | push (k : K) (b : Bool) (next : L)
  | pop (k : K) (next : Option Bool → L)
  | jump (next : L)
  | halt

structure Program (K L : Type) where
  input : K
  output : K
  start : L
  code : L → Instr K L

variable {K L : Type} [DecidableEq K]

def single (k : K) (xs : List Bool) : Stacks K := fun i => if i = k then xs else []

@[simp] lemma single_self (k : K) (xs : List Bool) : single k xs k = xs := by simp [single]

def Instr.act (s : Stacks K) : Instr K L → State K L
  | .push k b next => (some next,Function.update s k (b :: s k))
  | .pop k next => (some (next (s k).head?),Function.update s k (s k).tail)
  | .jump next => (some next,s)
  | .halt => (none,s)

def step (code : L → Instr K L) : State K L → Option (State K L)
  | (none,_) => none
  | (some pc,s) => some ((code pc).act s)

def run (code : L → Instr K L) : ℕ → State K L → Option (State K L)
  | 0,c => some c
  | t+1,c => (step code c).bind (run code t)

/-- Exact execution between two arbitrary control points. -/
def Exec (code : L → Instr K L) (t : ℕ) (pc : Option L) (s : Stacks K)
    (pc' : Option L) (s' : Stacks K) : Prop :=
  run code t (pc,s) = some (pc',s')

variable {code : L → Instr K L} {pc pc' pc'' : Option L} {s s' s'' : Stacks K} {t u : ℕ}

lemma run_add (code : L → Instr K L) (t u : ℕ) (c : State K L) :
    run code (t+u) c = (run code t c).bind (run code u) := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih =>
    rw [Nat.succ_add,run,run]
    cases step code c <;> simp [ih]

lemma Exec.refl (code : L → Instr K L) (pc : Option L) (s : Stacks K) :
    Exec code 0 pc s pc s := rfl

lemma Exec.trans (h : Exec code t pc s pc' s') (k : Exec code u pc' s' pc'' s'') :
    Exec code (t+u) pc s pc'' s'' := by
  unfold Exec at *
  rw [run_add,h]
  exact k

lemma Exec.one {i : L} {a : Instr K L} (h : code i = a) (s : Stacks K) :
    Exec code 1 (some i) s (a.act s).1 (a.act s).2 := by
  simp [Exec,run,step,h]

lemma Exec.push {i j : L} {k : K} {b : Bool} (h : code i = .push k b j) (s : Stacks K) :
    Exec code 1 (some i) s (some j) (Function.update s k (b :: s k)) := Exec.one h s

lemma Exec.pop {i : L} {k : K} {next : Option Bool → L} (h : code i = .pop k next) (s : Stacks K) :
    Exec code 1 (some i) s (some (next (s k).head?)) (Function.update s k (s k).tail) :=
  Exec.one h s

lemma Exec.jump {i j : L} (h : code i = .jump j) (s : Stacks K) :
    Exec code 1 (some i) s (some j) s := Exec.one h s

lemma Exec.halt {i : L} (h : code i = .halt) (s : Stacks K) :
    Exec code 1 (some i) s none s := Exec.one h s

/-- Stop at the first halt, returning all stacks. -/
def bounded (code : L → Instr K L) : ℕ → State K L → Option (Stacks K)
  | _,(none,z) => some z
  | 0,(some _,_) => none
  | m+1,(some i,z) => bounded code m ((code i).act z)

lemma bounded_iff (code : L → Instr K L) (m : ℕ) (pc : Option L) (s z : Stacks K) :
    bounded code m (pc,s) = some z ↔ ∃ t ≤ m, Exec code t pc s none z := by
  induction m generalizing pc s with
  | zero => cases pc <;> simp [bounded,Exec,run]
  | succ m ih =>
    cases pc with
    | none =>
      refine ⟨fun h => ⟨0,Nat.zero_le _,?_⟩,?_⟩
      · simp only [bounded,Option.some.injEq] at h
        exact h ▸ Exec.refl _ _ _
      rintro ⟨_|t,_,e⟩
      · simpa [Exec,run,bounded] using e
      simp [Exec,run,step] at e
    | some i =>
      rw [bounded]
      generalize k : (code i).act s = r
      obtain ⟨j,w⟩ := r
      rw [ih]
      constructor
      · rintro ⟨t,ht,e⟩
        exact ⟨t+1,Nat.succ_le_succ ht,by simpa [Exec,run,step,k] using e⟩
      rintro ⟨_|t,ht,e⟩
      · simp [Exec,run] at e
      exact ⟨t,Nat.le_of_succ_le_succ ht,by simpa [Exec,run,step,k] using e⟩

def Program.eval (P : Program K L) (xs : List Bool) (m : ℕ) : Option (List Bool) :=
  (bounded P.code m (some P.start,single P.input xs)).map (fun z => z P.output)

lemma Program.eval_iff (P : Program K L) (xs ys : List Bool) (m : ℕ) :
    P.eval xs m = some ys ↔ ∃ t ≤ m, ∃ z, Exec P.code t (some P.start) (single P.input xs) none z ∧
      z P.output = ys := by
  simp only [Program.eval,Option.map_eq_some_iff,bounded_iff]
  constructor
  · rintro ⟨z,⟨t,ht,e⟩,h⟩; exact ⟨t,ht,z,e,h⟩
  rintro ⟨t,ht,z,e,h⟩; exact ⟨z,⟨t,ht,e⟩,h⟩

/-! The translation uses one TM2 instruction per source transition.
Its three-state register only lives within the translation of pop.
All alphabets, including the scratch alphabets, are binary. -/

open Turing
abbrev Statement (K L : Type) := TM2.Stmt (fun _ : K => Bool) L (Option Bool)
abbrev Config (K L : Type) := TM2.Cfg (fun _ : K => Bool) L (Option Bool)

def branchTo (j : L) : Statement K L :=
  .load (fun _ => none) (.goto (fun _ => j))

def Instr.compile : Instr K L → Statement K L
  | .push k b j => .push k (fun _ => b) (.goto (fun _ => j))
  | .pop k next => .pop k (fun _ x => x)
      (.branch Option.isSome
        (.branch (fun x => x.getD false) (branchTo (next (some true))) (branchTo (next (some false))))
        (branchTo (next none)))
  | .jump j => .goto (fun _ => j)
  | .halt => .halt

def lift (c : State K L) : Config K L := ⟨c.1,none,c.2⟩

lemma compile_instr (a : Instr K L) (s : Stacks K) :
    TM2.stepAux a.compile none s = lift (a.act s) := by
  cases a with
  | pop k next =>
    simp only [Instr.compile,Instr.act,branchTo,TM2.stepAux,lift]
    cases (s k).head? with
    | none => rfl
    | some b => cases b <;> rfl
  | _ => rfl

lemma compile_step (code : L → Instr K L) (c : State K L) :
    TM2.step (Instr.compile ∘ code) (lift c) = (step code c).map lift := by
  rcases c with ⟨_|i,s⟩
  · rfl
  exact congrArg some (compile_instr (code i) s)

variable [Fintype K] [Fintype L]

def Program.tm (P : Program K L) : FinTM2 where
  K := K
  k₀ := P.input
  k₁ := P.output
  Γ _ := Bool
  Λ := L
  main := P.start
  σ := Option Bool
  initialState := none
  m := Instr.compile ∘ P.code

lemma compile_run (P : Program K L) (t : ℕ) (c : State K L) :
    (flip bind P.tm.step)^[t] (some (lift c)) = (run P.code t c).map lift := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,run]
    change (flip bind P.tm.step)^[t] (TM2.step (Instr.compile ∘ P.code) (lift c)) = _
    rw [compile_step]
    cases step P.code c with
    | some d => exact ih d
    | none =>
      exact Function.iterate_fixed (f := flip bind P.tm.step) (x := none) rfl t

lemma init_eq (P : Program K L) (xs : List Bool) :
    initList P.tm xs = lift (some P.start,single P.input xs) := by
  unfold initList lift
  congr 1

lemma halt_eq (P : Program K L) (ys : List Bool) :
    haltList P.tm ys = lift (none,single P.output ys) := by
  unfold haltList lift
  congr 1

theorem sound (P : Program K L) (f : List Bool → List Bool) (bound : Polynomial ℕ)
    (h : ∀ xs, ∃ t ≤ bound.eval xs.length,
      Exec P.code t (some P.start) (single P.input xs) none (single P.output (f xs))) :
    Nonempty (TM2ComputableInPolyTime bitEncoding bitEncoding f) := by
  choose t ht e using h
  refine ⟨{ tm := P.tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := bound
            outputsFun := fun xs => { steps := t xs, steps_le_m := ht xs, evals_in_steps := ?_ } }⟩
  change (flip bind P.tm.step)^[t xs] (some (initList P.tm (xs.map id))) =
    some (haltList P.tm ((f xs).map id))
  rw [List.map_id,List.map_id,init_eq,halt_eq,compile_run]
  exact congrArg (Option.map lift) (e xs)

end Rigidity.E3.Machine
