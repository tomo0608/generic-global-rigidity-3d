import Rigidity.Euclidean3.Complexity.Programs.PolyIterationCore

/-! Bounded iteration on words. A polynomial length bound for *all*
intermediate values controls the cost of every call to the step. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

theorem Computes.iterate {init w : Args m → Word} {step : Args (m+1) → Word}
    (hi : Computes init) (hw : Computes w) (hs : Computes step) (bound : Polynomial ℕ)
    (small : ∀ x i, i ≤ (w x).length →
      ((fun v => step (Fin.cons v x))^[i] (init x)).length ≤ bound.eval (size x)) :
    Computes (fun x => (fun v => step (Fin.cons v x))^[(w x).length] (init x)) := by
  obtain ⟨ki,pi,ci⟩ := hi
  obtain ⟨kw,pw,cw⟩ := hw
  obtain ⟨ks,ps,cs⟩ := hs
  let q := roundTime ps bound
  refine ⟨ki + kw + ks + 3, pi + pw + ((1+q) * pw + C 2),?_⟩
  intro K _ _ a o R lay cap
  obtain ⟨c,d,r,T,regs,space⟩ := reserve lay cap
  obtain ⟨I,ri⟩ := ci a o T regs.init (by omega)
  obtain ⟨W,rw⟩ := cw a c T regs.counter (by omega)
  obtain ⟨S,rs⟩ := cs (Fin.cons o a) d T regs.step (by omega)
  let body := round S d r o
  refine ⟨(I.seq W).seq (loop c (fun _ => body)),fun s ready => ?_⟩
  let x := read a s
  let val := fun i : ℕ => (fun v => step (Fin.cons v x))^[i] (init x)
  let y := Function.update s o (init x)
  have callI : Run I (pi.eval (size x)) s y :=
    ri _ ⟨ready.1,fun j hj => ready.2 j (regs.sub hj)⟩
  have readyW : Ready c T y := by
    constructor
    · simp [y,regs.co,ready.2 _ regs.cm]
    intro j hj
    have jo : j ≠ o := fun e => regs.init.fresh (e ▸ hj)
    simp [y,jo,ready.2 _ (regs.sub hj)]
  have same : read a y = x := funext fun j => Function.update_of_ne (lay.out j) _ _
  have callW := rw y readyW
  rw [same] at callW
  have run : ∀ i, i < (w x).length → ∀ xs,
      Run body (q.eval (size x)) (loaded s o c (val i) xs)
        (loaded s o c (val (i+1)) xs) := by
    intro i il xs
    exact regs.round_run ready rs xs (small x i il.le) (small x (i+1) il)
      (Function.iterate_succ_apply' (fun v => step (Fin.cons v x)) i (init x)).symm
  have iter := run_iterations regs.co (ready.2 c regs.cm) body (q.eval (size x))
    (w x).length val run 0 (w x) (Nat.zero_add _)
  apply ((callI.seq callW).seq iter).mono
  simp only [eval_add,eval_mul,eval_one,eval_C]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (cw.length_at x)) _) _

end Rigidity.E3.Poly
