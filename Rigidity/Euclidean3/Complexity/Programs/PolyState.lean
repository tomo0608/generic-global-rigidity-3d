import Rigidity.Euclidean3.Complexity.Programs.PolyStateBound

/-! The transition receives a unary time, the previous serialized state
and all original arguments. The comparison after applying `cutState`
allows a step to supply arbitrary values outside the new dimensions. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

theorem ComputesState.recIndex {a : Args m → ℕ} {w : Args m → Word}
    (ha : ComputesNat a) (hw : Computes w)
    (F : Args m → ℕ → State) (step : Args (m+2) → State)
    (init : ComputesState (fun x => F x 0)) (hs : ComputesState step)
    (bound : Polynomial ℕ)
    (small : ∀ x n, n ≤ (w x).length →
      (F x n).level ≤ bound.eval (size x) ∧
      (∀ k, (F x n).dims k ≤ bound.eval (size x)) ∧
      ∀ k l, l < a x → ∀ i, i < (F x n).dims k → ∀ j, j < (F x n).dims k →
        ratHeight ((F x n).data k l i j) ≤ bound.eval (size x))
    (next : ∀ x n, n < (w x).length →
      cutState (a x) (step (Fin.cons (unary n) (Fin.cons (encodeState (a x) (F x n)) x))) =
        cutState (a x) (F x (n+1))) :
    ComputesState (fun x => cutState (a x) (F x (w x).length)) := by
  obtain ⟨p,hp⟩ := ha.length
  have run := hw.recIndex (fun x n => encodeState (a x) (F x n)) (init.bits ha)
    (hs.bits ha.weaken.weaken) (stateBound p bound)
    (by
      intro x n le
      obtain ⟨hl,hd,ht⟩ := small x n le
      exact encodeState_length_le (hp x) hl hd ht)
    (by
      intro x n lt
      simp only [Fin.tail_cons]
      exact (encodeState_eq_iff _ _ _).mpr (next x n lt))
  simpa only [cut_decodeState_encode] using run.decodeState.cut ha

end Rigidity.E3.Poly
