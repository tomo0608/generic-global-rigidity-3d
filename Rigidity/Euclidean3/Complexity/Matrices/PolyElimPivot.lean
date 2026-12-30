import Rigidity.Euclidean3.Complexity.Matrices.PolyElimStep
import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixPivot
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


def elimStep (s : Word) :=
  countPivot s (pivotRow (rightWord s)) (pivotCol (rightWord s))

theorem Computes.elimStep (hs : Computes u) : Computes (fun x => Poly.elimStep (u x)) :=
  hs.countPivot hs.rightWord.pivotRow hs.rightWord.pivotCol

def elimRank (w : Word) : Word := leftWord (elimStep^[w.length] (startRank w))

theorem pivot_exists_fin {A : Matrix (Fin r) (Fin c) ℚ} (h : A ≠ 0) :
    ∃ i : Fin r, ∃ j : Fin c, pivotRow (encodeFinMatrix A) = i.val ∧
      pivotCol (encodeFinMatrix A) = j.val ∧ A i j ≠ 0 := by
  have nz : ∃ i < rows (encodeFinMatrix A), ∃ j < cols (encodeFinMatrix A),
      entry (encodeFinMatrix A) i j ≠ 0 := by
    by_contra! all
    apply h
    ext i j
    have e := all i.val (by simp [encodeFinMatrix]) j.val
      (by simp [encodeFinMatrix])
    simpa using e
  obtain ⟨hi,hj,piv⟩ := pivot_spec _ nz
  have hr : rows (encodeFinMatrix A) = r := rows_encode _ _ _
  have hc : cols (encodeFinMatrix A) = c := cols_encode _ _ _
  rw [hr] at hi
  rw [hc] at hj
  rw [entry_encodeFinMatrix,ofMatrix,dif_pos hi,dif_pos hj] at piv
  exact ⟨⟨_,hi⟩,⟨_,hj⟩,rfl,rfl,piv⟩

theorem elimStep_zero (k : ℕ) :
    elimStep (tally k (0 : Matrix (Fin r) (Fin c) ℚ)) =
      tally k (0 : Matrix (Fin r) (Fin c) ℚ) := by
  have z (i j : ℕ) : entry (encodeFinMatrix (0 : Matrix (Fin r) (Fin c) ℚ)) i j = 0 := by
    rw [entry_encodeFinMatrix]
    simp [ofMatrix]
  simp only [elimStep,countPivot,tally,right_join,z,if_true]

theorem elimStep_update (A : Matrix (Fin r) (Fin c) ℚ) (k : ℕ) (i : Fin r) (j : Fin c)
    (hi : pivotRow (encodeFinMatrix A) = i.val) (hj : pivotCol (encodeFinMatrix A) = j.val)
    (nz : A i j ≠ 0) :
    elimStep (tally k A) = tally (k+1)
      (Matrix.of fun a b => A a b - A a j * A i b / A i j) := by
  simp only [elimStep,tally,countPivot,right_join,left_join,hi,hj,entry_encodeFinMatrix,
    ofMatrix_apply,if_neg nz,pivotAt]
  rw [show rows (encodeFinMatrix A) = r from rows_encode _ _ _,
      show cols (encodeFinMatrix A) = c from cols_encode _ _ _]
  unfold encodeFinMatrix
  simp only [unary,List.replicate_succ]
  congr 1
  apply encodeMatrix_congr
  intro a ha b hb
  simp [pivotUpdate,ofMatrix,ha,hb]

end Rigidity.E3.Poly
