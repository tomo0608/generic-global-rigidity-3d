import Rigidity.StarFour
import Rigidity.StarFormula
open Matrix
noncomputable section
namespace Rigidity.Star
variable {R : Type} [Field R]

def third : Fin 6 → Fin 5 := ![3,2,2,1,1,1]
def fourth : Fin 6 → Fin 5 := ![4,4,3,4,3,2]
def orientation (R : Type) [Field R] : Fin 6 → R := ![1,-1,1,1,-1,1]

def signature (g : Direction R) (i : Index) :=
  triple (g 0) (g (third i.1)) (g (fourth i.1)) *
    g (left i.1) i.2.1 * g (right i.1) i.2.2

lemma signed_signature (g : Direction R) (i : Index) :
    vector g i = orientation R i.1 * signature g i := by
  rcases i with ⟨t,k,l⟩
  fin_cases t <;> simp [vector,signature,orientation,left,right,third,fourth,
    minor12,minor13,minor14,minor23,minor24,minor34]

def certificate (g : Kept → Direction R) : Matrix Kept Kept R :=
  Matrix.of fun i j => signature (g j) i.val

lemma rescale_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) (c : ι → R) (ne : ∀ i, c i ≠ 0)
    (eq : ∀ i j, A i j = c i * B i j) : A.det ≠ 0 ↔ B.det ≠ 0 := by
  have e : A = Matrix.diagonal c * B := by
    ext i j
    rw [Matrix.diagonal_mul,eq]
  have hn : (Matrix.diagonal c).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ne i
  rw [e,Matrix.det_mul,mul_ne_zero_iff,and_iff_right hn]

theorem certificate_iff (g : Kept → Direction R) :
    (sample g).det ≠ 0 ↔ (certificate g).det ≠ 0 := by
  have nz (t : Fin 6) : orientation R t ≠ 0 := by fin_cases t <;> simp [orientation]
  exact rescale_iff (sample g) (certificate g) (fun i => orientation R i.val.1)
    (fun i => nz _) (fun i j => signed_signature (g j) i.val)

theorem certificate_transfers {g : Kept → Direction R} (h : (certificate g).det ≠ 0) :
    (∀ (a : Fin 3 → Fin 3 → R) (q : Quad R), (fourMat q a).det ≠ 0 →
      ∃ j, (fourMat (firstFour (g j)) a).det ≠ 0) ∧
    (∀ (a b : Fin 4 → Fin 3 → R) (q : Direction R),
      form q (velocityRow q a) (velocityRow q b) ≠ 0 →
      ∃ j, form (g j) (velocityRow (g j) a) (velocityRow (g j) b) ≠ 0) := by
  have hs := (certificate_iff g).mpr h
  exact ⟨fun a _ => four_transfer hs a,fun a b _ => velocity_transfer hs a b⟩
end Rigidity.Star
