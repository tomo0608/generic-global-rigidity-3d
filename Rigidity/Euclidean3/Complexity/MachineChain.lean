import Rigidity.Euclidean3.Complexity.Machine

/-! Replace halt by a continuation and relabel finite control.
The replaced halt costs exactly one jump. This allows both straight-line
composition and back edges without changing the source time count. -/
namespace Rigidity.E3.Machine
variable {K L J : Type}

def Instr.link (f : L → J) (exit : Option J) : Instr K L → Instr K J
  | .push k b j => .push k b (f j)
  | .pop k next => .pop k (f ∘ next)
  | .jump j => .jump (f j)
  | .halt => exit.elim .halt Instr.jump

def linkPC (f : L → J) (exit : Option J) (pc : Option L) : Option J :=
  pc.elim exit (fun i => some (f i))

def Program.chain (P : Program K L) (Q : Program K J) : Program K (L ⊕ J) where
  input := P.input
  output := Q.output
  start := .inl P.start
  code
    | .inl i => (P.code i).link Sum.inl (some (.inr Q.start))
    | .inr j => (Q.code j).link Sum.inr none

variable [DecidableEq K] {code : L → Instr K L} {dest : J → Instr K J}
  {pc pc' : Option L} {s s' : Stacks K} {t : ℕ}

lemma Instr.link_act (a : Instr K L) (f : L → J) (exit : Option J) (s : Stacks K) :
    (a.link f exit).act s = (linkPC f exit (a.act s).1,(a.act s).2) := by
  cases a <;> cases exit <;> rfl

lemma Exec.link (e : Exec code t pc s pc' s') (f : L → J) (exit : Option J)
    (eq : ∀ i, dest (f i) = (code i).link f exit) :
    Exec dest t (linkPC f exit pc) s (linkPC f exit pc') s' := by
  induction t generalizing pc s with
  | zero =>
    simp only [Exec,run,Option.some.injEq,Prod.mk.injEq] at e
    rw [e.1,e.2]
    exact Exec.refl _ _ _
  | succ t ih =>
    cases pc with
    | none => simp [Exec,run,step] at e
    | some i =>
      have rest : Exec code t ((code i).act s).1 ((code i).act s).2 pc' s' := e
      change Exec dest _ (some (f i)) _ _ _
      simp only [Exec,run,step,eq,Instr.link_act,Option.bind_some]
      exact ih rest

lemma Exec.chain {P : Program K L} {Q : Program K J} {s₁ s₂ s₃ : Stacks K} {u : ℕ}
    (e : Exec P.code t (some P.start) s₁ none s₂)
    (d : Exec Q.code u (some Q.start) s₂ none s₃) :
    Exec (P.chain Q).code (t+u) (some (P.chain Q).start) s₁ none s₃ := by
  have a := e.link (dest := (P.chain Q).code) Sum.inl (some (.inr Q.start)) (fun _ => rfl)
  have b := d.link (dest := (P.chain Q).code) Sum.inr none (fun _ => rfl)
  exact a.trans b

lemma Instr.height (a : Instr K L) (s : Stacks K) (k : K) :
    ((a.act s).2 k).length ≤ (s k).length + 1 := by
  cases a with
  | push j b i => by_cases h : k = j <;> simp [Instr.act,h]
  | pop j next =>
    by_cases h : k = j <;> simp [Instr.act,h]
    omega
  | _ => simp [Instr.act]

lemma Exec.height (e : Exec code t pc s pc' s') (k : K) :
    (s' k).length ≤ (s k).length + t := by
  induction t generalizing pc s with
  | zero =>
    simp only [Exec,run,Option.some.injEq,Prod.mk.injEq] at e
    simp [e.2]
  | succ t ih =>
    cases pc with
    | none => simp [Exec,run,step] at e
    | some i =>
      have rest : Exec code t ((code i).act s).1 ((code i).act s).2 pc' s' := e
      have h := ih rest
      have l := (code i).height s k
      omega

end Rigidity.E3.Machine
