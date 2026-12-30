import Rigidity.Euclidean3.Complexity.Matrices.PolyWordMatrixHeight
import Rigidity.Euclidean3.Complexity.Programs.PolyTables
import Rigidity.Euclidean3.Complexity.Programs.PolySearchBest

/-! Powering a rational square matrix in deterministic polynomial bit
time for unary dimension and exponent. A zero exponent returns the
identity even for empty matrices. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def matrixPower (n t : ℕ) (B : Table) : Table := ofMatrix ((toMatrix n n B)^t)

@[simp] theorem toMatrix_matrixPower (n t : ℕ) (B : Table) :
    toMatrix n n (matrixPower n t B) = (toMatrix n n B)^t := toMatrix_ofMatrix _

theorem matrixPower_apply (n t : ℕ) (B : Table) (i j : Fin n) :
    matrixPower n t B i j = ((toMatrix n n B)^t) i j := ofMatrix_apply _ _ _

variable {n t : Args m → ℕ} {B : Args m → Table}

theorem WordMatrix.identity (hn : ComputesNat n) :
    Computes (fun x => encodeFinMatrix (1 : Matrix (Fin (n x)) (Fin (n x)) ℚ)) := by
  let I : Table := fun i j => if i = j then 1 else 0
  have h : ComputesTable (fun _ : Args m => I) :=
    (proj (Fin.succ 0)).natLength.iteRat (proj 0).natLength (.const 1) (.const 0)
  apply (h.matrix hn hn).bits.congr
  intro x
  apply encodeMatrix_congr
  intro i hi j hj
  simp [ofMatrix,hi,hj,Matrix.one_apply,Fin.ext_iff,I]

theorem ComputesMatrix.power (hb : ComputesMatrix n n B) (ht : ComputesNat t) :
    ComputesMatrix n n (fun x => matrixPower (n x) (t x) (B x)) := by
  let A := fun x => toMatrix (n x) (n x) (B x)
  have start : Computes (fun x => encodeFinMatrix ((A x)^0)) := by
    simpa only [pow_zero] using WordMatrix.identity hb.rows
  have base : Computes (fun x => encodeFinMatrix (A x)) := by
    apply hb.bits.congr
    intro x
    rw [encodeFinMatrix]
    simp only [A,ofMatrix_toMatrix,encodeMatrix_trim]
  have step := (proj (Fin.succ (0 : Fin (m+1)))).mulWords base.weaken.weaken
  obtain ⟨p,hp⟩ := hb.rows.length
  obtain ⟨q,hq⟩ := ht.length
  obtain ⟨b,hbnd⟩ := hb.bits.length
  let h := (p+(b*p*p+b))*q+1
  let budget := p+1 + (p+1 + p*(p*(C 2*(C 3*h+C 3)+1)))
  have iter := ht.bits.recIndex (fun x i => encodeFinMatrix ((A x)^i)) start step budget
  simp only [unary_length] at iter
  refine iter ?_ ?_
  · intro x i le
    have dim := hp x
    have ex := le.trans (hq x)
    have sz (j k : Fin (n x)) : ratHeight (A x j k) ≤ b.eval (size x) :=
      (encoded_height_le (B x) j.isLt k.isLt).trans (hbnd x)
    have lim (j k : Fin (n x)) : ratHeight (((A x)^i) j k) ≤ h.eval (size x) := by
      apply (ratHeight_matrix_pow _ sz _ _ _).trans
      simp only [h,eval_mul,eval_add,eval_one]
      gcongr
    apply (encodeFinMatrix_length_le lim).trans
    simp only [budget,eval_add,eval_mul,eval_C,eval_one]
    gcongr
  intro x i _
  simp only [Fin.cons_succ,Fin.cons_zero,Fin.tail_cons,mulWords_fin,pow_succ]
  rfl

theorem computes_matrixPower (hn : ComputesNat n) (ht : ComputesNat t) (hb : ComputesTable B) :
    ComputesTable (fun x => matrixPower (n x) (t x) (B x)) := by
  have h := ((hb.matrix hn hn).power ht).bits.table
  simpa only [entry_encode,matrixPower,trim_ofMatrix] using h

end Rigidity.E3.Poly
