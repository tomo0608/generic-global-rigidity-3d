import Rigidity.Euclidean3.Complexity.Matrices.PolyElimPivot
import Rigidity.Euclidean3.Complexity.Matrices.PolyMinor
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


/-! A bound on the length of a pivot tally suffices for the entire
iteration. The exponent depends only on the encoding and the minor
height estimate. -/

noncomputable def elimHeight : Polynomial ℕ :=
  let n := X + 1
  C 2 * (n*n + n*n*n + 1)

noncomputable def elimBound : Polynomial ℕ :=
  X + 1 + (X + (X + 1 + (X + 1 + X * (X * (C 2 * (C 3 * elimHeight + C 3) + 1)))))

theorem tally_bound {k l : ℕ} (A : Matrix (Fin r) (Fin c) ℚ)
    (rk : k ≤ l) (hr : r ≤ l) (hc : c ≤ l)
    (h : ∀ i j, ratHeight (A i j) ≤ 2 * minorBound (l+1) (l+1)) :
    (tally k A).length ≤ elimBound.eval l := by
  rw [tally,join_length,unary_length]
  simp only [elimBound,elimHeight,eval_X,eval_mul,eval_C,eval_add,eval_one]
  refine Nat.add_le_add (Nat.add_le_add_right rk _) (Nat.add_le_add rk ?_)
  apply (encodeFinMatrix_length_le h).trans
  exact Nat.add_le_add (Nat.add_le_add_right hr _) (Nat.add_le_add (Nat.add_le_add_right hc _)
    (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hc)))

theorem elim_computes_of_bound
    (bound : ∀ (w : Word) (n : ℕ), n ≤ w.length →
      (elimStep^[n] (startRank w)).length ≤ elimBound.eval w.length) :
    Computes (fun x : Args 1 => elimRank (x 0)) := by
  have start := (proj (0 : Fin 1)).startRank
  have step := (proj (0 : Fin 2)).elimStep
  have iter := start.iterate (proj 0) step elimBound (fun x i hi =>
    (bound (x 0) i hi).trans (mono _ (size_le x 0)))
  exact iter.leftWord

theorem startRank_fin (A : Matrix (Fin r) (Fin c) ℚ) :
    startRank (encodeFinMatrix A) = tally 0 A := by
  rw [startRank,normalizedMatrix,entry_encodeFinMatrix]
  simp [encodeFinMatrix,tally,unary]

end Rigidity.E3.Poly
