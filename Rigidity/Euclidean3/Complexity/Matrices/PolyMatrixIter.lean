import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixOps

/-! Iteration with a fixed rectangular shape. An intermediate bound on the
heights of in-range entries is sufficient for the accumulator cost. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

theorem ComputesMatrix.recIndex {r c : Args m → ℕ} {w : Args m → Word}
    (hw : Computes w) (F : Args m → ℕ → Table) (step : Args (m+2) → Table)
    (init : ComputesMatrix r c (fun x => F x 0))
    (hs : ComputesMatrix (fun z => r (Fin.tail (Fin.tail z)))
      (fun z => c (Fin.tail (Fin.tail z))) step)
    (bound : Polynomial ℕ)
    (height : ∀ x n, n ≤ (w x).length → ∀ i, i < r x → ∀ j, j < c x →
      ratHeight (F x n i j) ≤ bound.eval (size x))
    (next : ∀ x n, n < (w x).length → ∀ i, i < r x → ∀ j, j < c x →
      step (Fin.cons (unary n) (Fin.cons (encodeMatrix (r x) (c x) (F x n)) x)) i j =
        F x (n+1) i j) :
    ComputesMatrix r c (fun x => F x (w x).length) := by
  obtain ⟨p,hp⟩ := init.bits.length
  let b := p+1 + (p+1 + p*(p*(C 2*(C 3*bound+C 3)+1)))
  refine hw.recIndex (fun x n => encodeMatrix (r x) (c x) (F x n)) init.bits hs.bits b ?_ ?_
  · intro x n le
    have hr : r x ≤ p.eval (size x) := by
      simpa only [rows_encode] using (rows_le _).trans (hp x)
    have hc : c x ≤ p.eval (size x) := by
      simpa only [cols_encode] using (cols_le _).trans (hp x)
    apply (encodeMatrix_length_le (height x n le)).trans
    simp only [b,eval_add,eval_mul,eval_C,eval_one]
    exact Nat.add_le_add (Nat.add_le_add_right hr _)
      (Nat.add_le_add (Nat.add_le_add_right hc _)
        (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hc)))
  intro x n lt
  simp only [Fin.tail_cons]
  exact encodeMatrix_congr (next x n lt)

end Rigidity.E3.Poly
