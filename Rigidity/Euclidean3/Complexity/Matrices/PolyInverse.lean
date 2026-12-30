import Rigidity.Euclidean3.Complexity.Matrices.PolyInverseTime
import Rigidity.Euclidean3.Complexity.Matrices.PolyInverseBlocks

/-! Polynomial-time inversion of any nonsingular rational square matrix.
After the leading block vanishes, the negative of the last block is the
unique inverse. The program is total on all input words. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

namespace Inverse
variable {n : ℕ}

theorem Relations.result {A : Square n} {B : Square (n+n)} (h : Relations A B)
    (det : A.det ≠ 0) (stop : corner B = 0) : -last B = A⁻¹ := by
  have unit := isUnit_iff_ne_zero.mpr det
  have r : lower B = 0 := by
    calc
      lower B = A⁻¹ * (A * lower B) := by rw [← mul_assoc,Matrix.nonsing_inv_mul A unit,one_mul]
      _ = 0 := by rw [h.ar,stop,mul_zero]
  have left : -last B * A = 1 := by
    rw [Matrix.neg_mul]
    have e := congrArg (fun M : Square n => M - last B * A) (h.sa.trans r)
    simpa using e.symm
  calc
    -last B = -last B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A unit,mul_one]
    _ = A⁻¹ := by rw [← mul_assoc,left,one_mul]

theorem result (n : ℕ) (A : Table) (h : (toMatrix n n A).det ≠ 0) :
    ∃ B : Square (n+n), work n A = encodeFinMatrix B ∧ -last B = (toMatrix n n A)⁻¹ := by
  obtain ⟨B,eq,rel,stop⟩ := trace_end (full n A) (Relations (toMatrix n n A))
    (initial n A) (fun _ h i j _ => h.step i j)
  exact ⟨B,by rw [work,start_eq,eq],rel.result h stop⟩

end Inverse

theorem toMatrix_inverseTable (n : ℕ) (A : Table) (h : (toMatrix n n A).det ≠ 0) :
    toMatrix n n (inverseTable n A) = (toMatrix n n A)⁻¹ := by
  obtain ⟨B,eq,result⟩ := Inverse.result n A h
  rw [← result]
  ext i j
  rw [toMatrix,Matrix.of_apply,inverseTable,eq,entry_encodeFinMatrix,Matrix.neg_apply]
  exact congrArg Neg.neg (ofMatrix_apply B (Fin.natAdd n i) (Fin.natAdd n j))

theorem inverseTable_apply {n : ℕ} (A : Table) (h : (toMatrix n n A).det ≠ 0)
    (i j : Fin n) : inverseTable n A i j = (toMatrix n n A)⁻¹ i j := by
  rw [← toMatrix_inverseTable n A h]
  rfl

def inverseWords (w : Word) : Word :=
  encodeMatrix (rows w) (rows w) (inverseTable (rows w) (entry w))

theorem Computes.inverseWords {w : Args m → Word} (hw : Computes w) :
    Computes (fun x => Poly.inverseWords (w x)) :=
  ((computes_inverseTable hw.rows hw.table).matrix hw.rows hw.rows).bits

theorem inverseWords_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding inverseWords) :=
  (proj (0 : Fin 1)).inverseWords.unary

theorem inverseWords_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (h : A.det ≠ 0) :
    inverseWords (encodeFinMatrix A) = encodeFinMatrix A⁻¹ := by
  have valid : (toMatrix n n (ofMatrix A)).det ≠ 0 := by simpa
  have eq := toMatrix_inverseTable n (ofMatrix A) valid
  rw [toMatrix_ofMatrix] at eq
  rw [inverseWords,entry_encodeFinMatrix,
    show rows (encodeFinMatrix A) = n from rows_encode _ _ _,← eq,
    encodeFinMatrix,ofMatrix_toMatrix,encodeMatrix_trim]

end Rigidity.E3.Poly
