import Rigidity.Euclidean3.Complexity.MachineChain

/-! Cleaning scratch stacks for the final configuration required by
Mathlib. Every discarded symbol costs one pop. Each stack costs two
more instructions to observe the empty stack and exit the loop. -/
namespace Rigidity.E3.Machine
variable {K L : Type}

def drain (k : K) : Program K Bool where
  input := k
  output := k
  start := false
  code
    | false => .pop k (fun x => !x.isSome)
    | true => .halt

def ClearLabels : List K → Type
  | [] => Unit
  | _ :: ks => Bool ⊕ ClearLabels ks

instance clearFinite : (ks : List K) → Fintype (ClearLabels ks)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: ks =>
    letI := clearFinite ks
    inferInstanceAs (Fintype (Bool ⊕ ClearLabels ks))

def clear (out : K) : (ks : List K) → Program K (ClearLabels ks)
  | [] => ⟨out,out,(),fun _ => .halt⟩
  | k :: ks => (drain k).chain (clear out ks)

@[simp] lemma clear_output (out : K) (ks : List K) : (clear out ks).output = out := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact ih

variable [DecidableEq K]

def eraseMany (ks : List K) (s : Stacks K) : Stacks K :=
  fun k => if k ∈ ks then [] else s k

lemma drain_exec (k : K) (s : Stacks K) :
    Exec (drain k).code ((s k).length+2) (some (drain k).start) s none (Function.update s k []) := by
  generalize eq : s k = xs
  induction xs generalizing s with
  | nil =>
    simp [Exec,run,step,drain,Instr.act,eq]
  | cons b xs ih =>
    have h := ih (Function.update s k xs) (by simp)
    rw [Function.update_idem] at h
    simp only [List.length_cons,Nat.add_assoc]
    change Exec (drain k).code (xs.length+2+1) (some false) s none _
    simp only [Exec,run,step,drain,Instr.act,eq,List.head?_cons,List.tail_cons,Option.isSome_some,
      Bool.not_true,Option.bind_some]
    exact h

lemma clear_exec (out : K) (ks : List K) (s : Stacks K) (m : ℕ) (h : ∀ k, (s k).length ≤ m) :
    ∃ t ≤ ks.length * (m+2) + 1,
      Exec (clear out ks).code t (some (clear out ks).start) s none (eraseMany ks s) := by
  induction ks generalizing s with
  | nil =>
    have eq : eraseMany [] s = s := by funext i; simp [eraseMany]
    rw [eq]
    exact ⟨1,by simp,by rfl⟩
  | cons k ks ih =>
    let u := Function.update s k []
    have hu (i) : (u i).length ≤ m := by
      by_cases e : i = k
      · simp [u,e]
      simpa [u,e] using h i
    obtain ⟨t,ht,e⟩ := ih u hu
    have d : eraseMany (k :: ks) s = eraseMany ks u := by
      funext i
      by_cases g : i = k <;> simp [eraseMany,u,g]
    rw [d]
    refine ⟨_,?_,Exec.chain (P := drain k) (Q := clear out ks) (drain_exec k s) e⟩
    rw [List.length_cons,Nat.succ_mul]
    have := h k
    omega

def Program.cleanup (P : Program K L) (ks : List K) : Program K (L ⊕ ClearLabels ks) :=
  P.chain (clear P.output ks)

lemma cleanup_exec (P : Program K L) (ks : List K) (covers : ∀ k, k ∈ ks ↔ k ≠ P.output)
    (xs ys : List Bool) (m : ℕ) (h : P.eval xs m = some ys) :
    ∃ t ≤ m + ks.length * (xs.length + m + 2) + 1,
      Exec (P.cleanup ks).code t (some (P.cleanup ks).start) (single (P.cleanup ks).input xs)
        none (single (P.cleanup ks).output ys) := by
  obtain ⟨t,ht,s,e,a⟩ := (P.eval_iff xs ys m).mp h
  have height (k) : (s k).length ≤ xs.length + m := by
    have b := e.height k
    have l : ((single P.input xs) k).length ≤ xs.length := by
      by_cases z : k = P.input <;> simp [single,z]
    omega
  obtain ⟨u,hu,d⟩ := clear_exec P.output ks s _ height
  have eq : single (P.cleanup ks).output ys = eraseMany ks s := by
    change single (clear P.output ks).output ys = _
    rw [clear_output]
    funext k
    by_cases z : k = P.output <;> simp [single,eraseMany,covers,z,a]
  rw [eq]
  exact ⟨t+u,by omega,Exec.chain (P := P) (Q := clear P.output ks) e d⟩

open Polynomial in
theorem sound_output [Fintype K] [Fintype L] (P : Program K L) (f : List Bool → List Bool)
    (bound : Polynomial ℕ) (h : ∀ xs, P.eval xs (bound.eval xs.length) = some (f xs)) :
    Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding f) := by
  let ks := (Finset.univ.erase P.output).toList
  have cover (k : K) : k ∈ ks ↔ k ≠ P.output := by simp [ks]
  apply sound (P.cleanup ks) f (bound + C ks.length * (X + bound + C 2) + 1)
  intro xs
  simpa only [eval_add,eval_mul,eval_X,eval_C,eval_one] using
    cleanup_exec P ks cover xs (f xs) _ (h xs)

end Rigidity.E3.Machine
