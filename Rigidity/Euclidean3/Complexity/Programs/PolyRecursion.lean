import Rigidity.Euclidean3.Complexity.Programs.PolyCountdown

/-! A bounded recursion scheme with a unary index. The step receives
the index, accumulator and original arguments, in that order. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

theorem Computes.countdown {w : Args m → Word} {step : Args (m+2) → Word}
    (hw : Computes w) (F : Args m → ℕ → Word) (hi : Computes (fun x => F x 0))
    (hs : Computes step) (bound : Polynomial ℕ)
    (small : ∀ x i, i ≤ (w x).length → (F x i).length ≤ bound.eval (size x))
    (next : ∀ x i (xs : Word), i+1+xs.length = (w x).length →
      step (Fin.cons xs (Fin.cons (F x i) x)) = F x (i+1)) :
    Computes (fun x => F x (w x).length) := by
  obtain ⟨ki,pi,ci⟩ := hi
  obtain ⟨kw,pw,cw⟩ := hw
  obtain ⟨ks,ps,cs⟩ := hs
  let q := roundTime ps (pw + bound)
  refine ⟨ki + kw + ks + 3, pi + pw + ((1+q) * pw + C 2),?_⟩
  intro K _ _ a o R lay cap
  obtain ⟨c,d,r,T,regs,space⟩ := reserve lay cap
  obtain ⟨I,ri⟩ := ci a o T regs.init (by omega)
  obtain ⟨W,rw⟩ := cw a c T regs.counter (by omega)
  obtain ⟨S,rs⟩ := cs _ _ _ regs.count_layout (by omega)
  let body := round S d r o
  refine ⟨(I.seq W).seq (loop c (fun _ => body)),fun s ready => ?_⟩
  let x := read a s
  let y := Function.update s o (F x 0)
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
  have run : ∀ i (xs : Word), i+1+xs.length = (w x).length →
      Run body (q.eval (size x)) (loaded s o c (F x i) xs)
        (loaded s o c (F x (i+1)) xs) := by
    intro i xs il
    refine regs.count_run (bound := pw + bound) ready rs ?_ ?_ (next x i xs il)
    · rw [eval_add]
      exact Nat.add_le_add ((show xs.length ≤ (w x).length by omega).trans (cw.length_at x))
        (small x i (by omega))
    rw [eval_add]
    exact (small x (i+1) (by omega)).trans (Nat.le_add_left _ _)
  have iter := run_countdown regs.co (ready.2 c regs.cm) body (q.eval (size x))
    (w x).length (F x) run 0 (w x) (Nat.zero_add _)
  apply ((callI.seq callW).seq iter).mono
  simp only [eval_add,eval_mul,eval_one,eval_C]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (cw.length_at x)) _) _

theorem Computes.recIndex {w : Args m → Word} {step : Args (m+2) → Word}
    (hw : Computes w) (F : Args m → ℕ → Word) (hi : Computes (fun x => F x 0))
    (hs : Computes step) (bound : Polynomial ℕ)
    (small : ∀ x i, i ≤ (w x).length → (F x i).length ≤ bound.eval (size x))
    (next : ∀ x i, i < (w x).length →
      step (Fin.cons (List.replicate i true) (Fin.cons (F x i) x)) = F x (i+1)) :
    Computes (fun x => F x (w x).length) := by
  let index := fun z : Args (m+2) =>
    List.replicate ((w (Fin.tail (Fin.tail z))).drop (false :: z 0).length).length true
  have hindex : Computes index :=
    (hw.weaken.weaken.drop ((proj 0).prefix false)).unaryLength
  have hs' := hs.cons hindex (g := fun z => Fin.tail z) (fun j => proj j.succ)
  refine hw.countdown F hi hs' bound small ?_
  intro x i xs il
  have eq : index (Fin.cons xs (Fin.cons (F x i) x)) = List.replicate i true := by
    simp only [index,Fin.tail_cons,Fin.cons_zero,List.length_cons,List.length_drop]
    rw [show (w x).length - (xs.length+1) = i by omega]
  simp only [eq,Fin.tail_cons]
  exact next x i (by omega)

end Rigidity.E3.Poly
