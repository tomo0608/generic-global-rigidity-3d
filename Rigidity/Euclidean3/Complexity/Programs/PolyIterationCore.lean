import Rigidity.Euclidean3.Complexity.Programs.PolyMove

/-! The counter and two auxiliary stacks are private to a bounded
iteration. The individual calls share the rest of the workspace. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

structure IterRegs (a : Fin m → K) (o c d r : K) (R T : Finset K) : Prop where
  init : Layout a o T
  counter : Layout a c T
  step : Layout (Fin.cons o a) d T
  sub : T ⊆ R
  cm : c ∈ R
  dm : d ∈ R
  rm : r ∈ R
  co : c ≠ o
  dc : d ≠ c
  dr : d ≠ r
  dout : d ≠ o
  rc : r ≠ c
  ro : r ≠ o

variable [DecidableEq K] {a : Fin m → K} {o c d r : K} {R T : Finset K}

lemma reserve (lay : Layout a o R) (cap : n + 3 ≤ R.card) :
    ∃ c d r T, IterRegs a o c d r R T ∧ n ≤ T.card := by
  obtain ⟨c,cm⟩ := card_pos.mp (show 0 < R.card by omega)
  have cs := card_erase_of_mem cm
  obtain ⟨d,dm'⟩ := card_pos.mp (show 0 < (R.erase c).card by omega)
  have ds := card_erase_of_mem dm'
  obtain ⟨r,rm'⟩ := card_pos.mp (show 0 < ((R.erase c).erase d).card by omega)
  have rs := card_erase_of_mem rm'
  let T := ((R.erase c).erase d).erase r
  have sub : T ⊆ R := fun _ h =>
    (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2
  obtain ⟨dc,dm⟩ := mem_erase.mp dm'
  obtain ⟨rd,rm''⟩ := mem_erase.mp rm'
  obtain ⟨rc,rm⟩ := mem_erase.mp rm''
  have out (i) (hi : i ∈ R) : i ≠ o := fun e => lay.fresh (e ▸ hi)
  have input (i) : a i ∉ T := fun h => lay.input i (sub h)
  have fresh : o ∉ T := fun h => lay.fresh (sub h)
  have init : Layout a o T := ⟨lay.out,input,fresh⟩
  have w : Layout a c T := ⟨fun j h => lay.input j (h.symm ▸ cm),input,by simp [T]⟩
  have step : Layout (Fin.cons o a) d T := by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact (out d dm).symm
      | succ j => simpa using (show a j ≠ d from fun e => lay.input j (e.symm ▸ dm))
    · intro i
      cases i using Fin.cases with
      | zero => exact fresh
      | succ j => simpa using input j
    · simp [T]
  exact ⟨c,d,r,T,⟨init,w,step,sub,cm,dm,rm,out c cm,dc,rd.symm,out d dm,rc,out r rm⟩,
    by unfold T; omega⟩

lemma size_cons (w : Word) (x : Args m) : size (Fin.cons w x) = w.length + size x := by
  simp [size,Fin.sum_univ_succ]

lemma IterRegs.read_loaded (regs : IterRegs a o c d r R T) (s : Stacks K) (w xs : Word) :
    read (Fin.cons o a) (loaded s o c w xs) = Fin.cons w (read a s) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change loaded s o c w xs o = w
    simp [loaded,regs.co.symm]
  | succ j => simp [read,loaded,regs.init.out j,regs.counter.out j]

lemma IterRegs.ready_loaded (regs : IterRegs a o c d r R T) {s : Stacks K}
    (ready : Ready o R s) (w xs : Word) : Ready d T (loaded s o c w xs) := by
  constructor
  · simp [loaded,regs.dc,regs.dout,ready.2 _ regs.dm]
  intro j hj
  have jo : j ≠ o := fun e => regs.init.fresh (e ▸ hj)
  have jc : j ≠ c := fun e => regs.counter.fresh (e ▸ hj)
  simp [loaded,jo,jc,ready.2 _ (regs.sub hj)]

noncomputable def roundTime (p bound : Polynomial ℕ) : Polynomial ℕ :=
  p.comp (bound + X) + (bound + C 2) + (C 6 * bound + C 4)

lemma IterRegs.round_run (regs : IterRegs a o c d r R T) {s : Stacks K} (ready : Ready o R s)
    {A : Block K} {step : Args (m+1) → Word} {p bound : Polynomial ℕ}
    (call : ∀ u, Ready d T u →
      Run A (p.eval (size (read (Fin.cons o a) u))) u
        (Function.update u d (step (read (Fin.cons o a) u))))
    {w v : Word} (xs : Word)
    (hw : w.length ≤ bound.eval (size (read a s)))
    (hv : v.length ≤ bound.eval (size (read a s)))
    (next : step (Fin.cons w (read a s)) = v) :
    Run (round A d r o) ((roundTime p bound).eval (size (read a s)))
      (loaded s o c w xs) (loaded s o c v xs) := by
  have ok := regs.ready_loaded ready w xs
  have e := call _ ok
  rw [regs.read_loaded,size_cons,next] at e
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
    (Nat.add_le_add_right hw _)) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _)

end Rigidity.E3.Poly
