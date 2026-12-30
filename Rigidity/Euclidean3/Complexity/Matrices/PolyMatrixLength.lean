import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixCode

/-! Encoded size bounds in both directions. All read-side bounds hold
for arbitrary words, including a truncated field or missing separator. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

lemma enumerate_length (n : ℕ) (f : ℕ → Word) :
    (enumerate n f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with
  | zero => simp [enumerate]
  | succ n ih => rw [enumerate_succ,List.length_append,ih,Finset.sum_range_succ]

theorem encodeMatrix_length (r c : ℕ) (A : Table) :
    (encodeMatrix r c A).length = r+1 + (c+1 +
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range c, (2*(encodeRat (A i j)).length + 1)) := by
  simp only [encodeMatrix,List.length_append,header_length,matrixBody,fields,
    enumerate_length,frame_length]

theorem encodeMatrix_length_le {r c h : ℕ} {A : Table}
    (height : ∀ i, i < r → ∀ j, j < c → ratHeight (A i j) ≤ h) :
    (encodeMatrix r c A).length ≤ r+1 + (c+1 + r*(c*(2*(3*h+3)+1))) := by
  rw [encodeMatrix_length]
  refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
  have one (i) (hi : i ∈ Finset.range r) (j) (hj : j ∈ Finset.range c) :
      2*(encodeRat (A i j)).length + 1 ≤ 2*(3*h+3)+1 := by
    have := height i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have := encodeRat_length_le (A i j)
    omega
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range r) (fun i hi =>
      Finset.sum_le_sum (s := Finset.range c) (one i hi))

theorem unmark_length_le (w : Word) : (unmark w).length ≤ w.length := by
  simp [unmark]

theorem rows_le (w : Word) : rows w ≤ w.length := scan_le w w.length

theorem cols_le (w : Word) : cols w ≤ w.length :=
  (rows_le (unmark w)).trans (unmark_length_le _)

theorem entry_height_le (w : Word) (i j : ℕ) :
    ratHeight (entry w i j) ≤ max 1 w.length := by
  unfold entry trim
  split
  · apply (ratHeight_decode _).trans
    exact max_le_max le_rfl ((leftWord_length_le _).trans ((skipFields_length_le _ _).trans
      ((unmark_length_le _).trans (unmark_length_le _))))
  exact (show ratHeight 0 ≤ 1 by simp [ratHeight]).trans (le_max_left _ _)

theorem encoded_height_le {r c i j : ℕ} (A : Table) (hi : i < r) (hj : j < c) :
    ratHeight (A i j) ≤ (encodeMatrix r c A).length := by
  have h := entry_height_le (encodeMatrix r c A) i j
  rw [entry_encode_of_lt A hi hj] at h
  exact h.trans (max_le (by rw [encodeMatrix_length]; omega) le_rfl)

end Rigidity.E3.Poly
