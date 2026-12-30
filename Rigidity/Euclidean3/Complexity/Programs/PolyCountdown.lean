import Rigidity.Euclidean3.Complexity.Arithmetic.PolyUnary

/-! Index-aware iteration. The step reads the remaining portion of the
counter as an extra argument. Its length determines the current index. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

variable [DecidableEq K] {a : Fin m → K} {o c d r : K} {R T : Finset K} {s : Stacks K}

theorem run_countdown (co : c ≠ o) (sc : s c = []) (A : Block K) (cost n : ℕ)
    (val : ℕ → Word) (step : ∀ i (xs : Word), i+1+xs.length = n →
      Run A cost (loaded s o c (val i) xs) (loaded s o c (val (i+1)) xs))
    (i : ℕ) (xs : Word) (len : i + xs.length = n) :
    Run (loop c (fun _ => A)) ((1+cost) * xs.length + 2)
      (loaded s o c (val i) xs) (Function.update s o (val n)) := by
  induction xs generalizing i with
  | nil =>
    have eq : i = n := by simpa using len
    have emp : Function.update s o (val n) c = [] := by simp [co,sc]
    have id : loaded s o c (val n) [] = Function.update s o (val n) := by
      unfold loaded
      rw [← emp,Function.update_eq_self]
    rw [eq,id]
    exact run_empty _ emp
  | cons b xs ih =>
    rw [List.length_cons] at len
    have head : loaded s o c (val i) (b :: xs) c = b :: xs := Function.update_self _ _ _
    have e : Run A cost (Function.update (loaded s o c (val i) (b :: xs)) c xs)
        (loaded s o c (val (i+1)) xs) := by
      unfold loaded
      rw [Function.update_idem]
      exact step i xs (by omega)
    exact (Run.loop_step (body := fun _ => A) head e (ih (i+1) (by omega))).mono
      (by rw [List.length_cons,Nat.mul_succ]; omega)

omit [DecidableEq K] in
lemma IterRegs.count_layout (regs : IterRegs a o c d r R T) :
    Layout (Fin.cons c (Fin.cons o a)) d T := by
  refine ⟨?_,?_,regs.step.fresh⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact regs.dc.symm
    | succ j => simpa using regs.step.out j
  · intro i
    cases i using Fin.cases with
    | zero => exact regs.counter.fresh
    | succ j => simpa using regs.step.input j

lemma IterRegs.count_read (regs : IterRegs a o c d r R T) (s : Stacks K) (w xs : Word) :
    read (Fin.cons c (Fin.cons o a)) (loaded s o c w xs) = Fin.cons xs (Fin.cons w (read a s)) := by
  rw [← regs.read_loaded s w xs]
  funext i
  cases i using Fin.cases with
  | zero => exact Function.update_self _ _ _
  | succ j => simp [read]

lemma IterRegs.count_run (regs : IterRegs a o c d r R T) (ready : Ready o R s)
    {A : Block K} {step : Args (m+2) → Word} {p bound : Polynomial ℕ}
    (call : ∀ u, Ready d T u →
      Run A (p.eval (size (read (Fin.cons c (Fin.cons o a)) u))) u
        (Function.update u d (step (read (Fin.cons c (Fin.cons o a)) u))))
    {w v xs : Word} (hw : xs.length + w.length ≤ bound.eval (size (read a s)))
    (hv : v.length ≤ bound.eval (size (read a s)))
    (next : step (Fin.cons xs (Fin.cons w (read a s))) = v) :
    Run (round A d r o) ((roundTime p bound).eval (size (read a s)))
      (loaded s o c w xs) (loaded s o c v xs) := by
  have ok := regs.ready_loaded ready w xs
  have e := call _ ok
  rw [regs.count_read,size_cons,size_cons,← Nat.add_assoc,next] at e
  have emp : loaded s o c w xs r = [] := by
    simp [loaded,regs.rc,regs.ro,ready.2 _ regs.rm]
  have run := run_round regs.dr regs.ro regs.dout ok.1 emp e
  have top : loaded s o c w xs o = w := by simp [loaded,regs.co.symm]
  have put : Function.update (loaded s o c w xs) o v = loaded s o c v xs := by
    unfold loaded
    rw [Function.update_comm regs.co,Function.update_idem]
  rw [top,put] at run
  apply run.mono
  simp only [roundTime,eval_add,eval_mul,eval_comp,eval_C,eval_X]
  exact Nat.add_le_add (Nat.add_le_add (mono p (Nat.add_le_add_right hw _))
    (Nat.add_le_add_right ((Nat.le_add_left _ _).trans hw) _))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _)

end Rigidity.E3.Poly
