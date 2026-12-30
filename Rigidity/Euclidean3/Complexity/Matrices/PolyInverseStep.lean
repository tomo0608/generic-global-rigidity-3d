import Rigidity.Euclidean3.Complexity.Pencils.PolyRank
import Rigidity.Euclidean3.Complexity.Programs.PolyTables

/-! Eliminate the upper left block of the augmented matrix
`[[A,I],[I,0]]`. Nonzero pivots are sought in that block alone and
applied to the full matrix. -/
open Polynomial
namespace Rigidity.E3.Poly
namespace Inverse
open PC.Elimination
variable {m n : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def augment (n : ℕ) (A : Table) : Table := fun i j =>
  if i < n then
    if j < n then A i j else if n+i = j then 1 else 0
  else
    if j < n then (if i = n+j then 1 else 0) else 0

def full (n : ℕ) (A : Table) : Square (n+n) :=
  toMatrix (n+n) (n+n) (augment n A)

def corner (B : Square (n+n)) : Square n := B.submatrix (Fin.castAdd n) (Fin.castAdd n)

def step (n : ℕ) (w : Word) : Word :=
  let v := encodeMatrix n n (entry w)
  let i := pivotRow v
  let j := pivotCol v
  if entry v i j = 0 then w else pivotAt w i j

def start (n : ℕ) (A : Table) : Word := encodeMatrix (n+n) (n+n) (augment n A)

theorem start_eq (n : ℕ) (A : Table) : start n A = encodeFinMatrix (full n A) := by
  rw [full,encodeFinMatrix,ofMatrix_toMatrix,encodeMatrix_trim]
  rfl

theorem corner_encode (B : Square (n+n)) :
    encodeMatrix n n (entry (encodeFinMatrix B)) = encodeFinMatrix (corner B) := by
  rw [entry_encodeFinMatrix,encodeFinMatrix]
  apply encodeMatrix_congr
  intro i hi j hj
  have hi' := Nat.lt_add_right n hi
  have hj' := Nat.lt_add_right n hj
  simp only [ofMatrix,dif_pos hi',dif_pos hj',dif_pos hi,dif_pos hj,corner,Matrix.submatrix_apply]
  rfl

theorem step_stop (B : Square (n+n)) (h : corner B = 0) :
    step n (encodeFinMatrix B) = encodeFinMatrix B := by
  have zero (i j) : entry (encodeFinMatrix (0 : Square n)) i j = 0 := by
    rw [entry_encodeFinMatrix]
    simp [ofMatrix]
  simp only [step,corner_encode,h,zero,if_true]

theorem step_update (B : Square (n+n)) (i j : Fin n)
    (hi : pivotRow (encodeFinMatrix (corner B)) = i.val)
    (hj : pivotCol (encodeFinMatrix (corner B)) = j.val)
    (nz : corner B i j ≠ 0) :
    step n (encodeFinMatrix B) =
      encodeFinMatrix (update B (Fin.castAdd n i) (Fin.castAdd n j)) := by
  simp only [step,corner_encode,hi,hj]
  simp only [entry_encodeFinMatrix,ofMatrix_apply,if_neg nz,pivotAt]
  rw [show rows (encodeFinMatrix B) = n+n from rows_encode _ _ _,
    show cols (encodeFinMatrix B) = n+n from cols_encode _ _ _,encodeFinMatrix]
  apply encodeMatrix_congr
  intro a ha b hb
  have hi' := Nat.lt_add_right n i.isLt
  have hj' := Nat.lt_add_right n j.isLt
  simp only [pivotUpdate,ofMatrix,dif_pos ha,dif_pos hb,dif_pos hi',dif_pos hj']
  rfl

theorem corner_update (B : Square (n+n)) (i j : Fin n) :
    corner (update B (Fin.castAdd n i) (Fin.castAdd n j)) = update (corner B) i j := rfl

end Inverse
end Rigidity.E3.Poly
