import Rigidity.Euclidean3.Complexity.Programs.PolyStackCore

/-! Bounded recursion on a family of matrices, using a single encoded
stack. Neither the transition law nor the bit-height estimate requires
information beyond the three declared dimensions. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

theorem ComputesTables.recIndex {a r c : Args m → ℕ} {w : Args m → Word}
    (ha : ComputesNat a) (hr : ComputesNat r) (hc : ComputesNat c) (hw : Computes w)
    (F : Args m → ℕ → Tables) (step : Args (m+2) → Tables)
    (init : ComputesTables (fun x => F x 0)) (hs : ComputesTables step)
    (bound : Polynomial ℕ)
    (height : ∀ x n, n ≤ (w x).length → ∀ l, l < a x → ∀ i, i < r x → ∀ j, j < c x →
      ratHeight (F x n l i j) ≤ bound.eval (size x))
    (next : ∀ x n, n < (w x).length → ∀ l, l < a x → ∀ i, i < r x → ∀ j, j < c x →
      step (Fin.cons (unary n) (Fin.cons
        (encodeMatrix (a x * r x) (c x) (Poly.stack (r x) (F x n))) x)) l i j =
        F x (n+1) l i j) :
    ComputesTables (fun x => cutTables (a x) (r x) (c x) (F x (w x).length)) := by
  let packed := fun x n => Poly.stack (r x) (F x n)
  let advance := fun z : Args (m+2) => Poly.stack (r (Fin.tail (Fin.tail z))) (step z)
  have start := (init.stack hr).matrix (ha.mul hr) hc
  have update := (hs.stack hr.weaken.weaken).matrix (ha.mul hr).weaken.weaken hc.weaken.weaken
  have run : ComputesMatrix (fun x => a x * r x) c (fun x => packed x (w x).length) := by
    refine ComputesMatrix.recIndex hw packed advance start update bound ?_ ?_
    · intro x n le t ht j hj
      obtain ⟨hl,hi⟩ := stack_row_bounds ht
      exact height x n le _ hl _ hi _ hj
    intro x n lt t ht j hj
    obtain ⟨hl,hi⟩ := stack_row_bounds ht
    simp only [advance,Fin.tail_cons]
    exact next x n lt _ hl _ hi _ hj
  have result := (run.bits.table.unstack hr).cut ha hr hc
  simpa only [packed,cut_unstack_entry] using result

end Rigidity.E3.Poly
