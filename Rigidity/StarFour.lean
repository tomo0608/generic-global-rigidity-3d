import Rigidity.StarVelocity
open Matrix Finset
noncomputable section
namespace Rigidity.Star
variable {R : Type} [Field R]

abbrev Quad (R : Type) := Fin 4 → Fin 3 → R
def firstFour (g : Direction R) : Quad R := fun i => g i.castSucc

def extra : Fin 4 → Fin 3 → R := fun i k => if i = 3 ∧ k = 0 then 1 else 0
def pad (a : Fin 3 → Fin 3 → R) : Fin 4 → Fin 3 → R := Fin.snoc a 0

lemma extra_row (g : Direction R) : velocityRow g extra = block g 4 0 := by
  simp +decide [velocityRow,extra,Fin.sum_univ_succ]

def fourMat (q : Quad R) (a : Fin 3 → Fin 3 → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![Fin.cons 0 (fun i : Fin 3 => ∑ k, a i k * q i.succ k),
    fun i => q i 0,fun i => q i 1,fun i => q i 2]

lemma row_value (g : Direction R) (a : Fin 4 → Fin 3 → R) (i : Fin 4) :
    velocityRow g a i.succ = ∑ k, a i k * g i.succ k := by
  unfold velocityRow
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [Finset.sum_apply,block]
  · intro j _ ne
    simp [Finset.sum_apply,block,Pi.single_apply,Ne.symm ne]
  · simp

lemma four_submatrix (g : Direction R) (a : Fin 3 → Fin 3 → R) :
    (mat g (block g 4 0) (velocityRow g (pad a))).submatrix Fin.succ (4 : Fin 5).succAbove =
      fourMat (firstFour g) a := by
  ext i j
  have cast (j : Fin 4) : (4 : Fin 5).succAbove j = j.castSucc := by fin_cases j <;> rfl
  rw [Matrix.submatrix_apply,cast]
  fin_cases i
  · change velocityRow g (pad a) j.castSucc = Fin.cons (α := fun _ : Fin 4 => R) (0:R)
      (fun i : Fin 3 => ∑ k, a i k * firstFour g i.succ k) j
    cases j using Fin.cases with
    | zero => simp [velocityRow,Finset.sum_apply,block,Pi.single_apply]
    | succ j =>
      have eq : j.succ.castSucc = j.castSucc.succ := rfl
      rw [Fin.cons_succ,eq,row_value]
      simp [pad,firstFour,eq]
  all_goals rfl

lemma pad_det (g : Direction R) (a : Fin 3 → Fin 3 → R) :
    form g (velocityRow g extra) (velocityRow g (pad a)) =
      g 4 0 * (fourMat (firstFour g) a).det := by
  rw [extra_row,form,det_succ_row_zero,Finset.sum_eq_single (4:Fin 5)]
  · rw [four_submatrix]
    norm_num [mat,block,show (4:Fin 5).val = 4 from rfl]
  · intro j _ hj
    simp [mat,block,Pi.single_apply,hj]
  · simp

theorem four_transfer {g : Kept → Direction R} (h : (sample g).det ≠ 0)
    (a : Fin 3 → Fin 3 → R) {q : Quad R} (hq : (fourMat q a).det ≠ 0) :
    ∃ j, (fourMat (firstFour (g j)) a).det ≠ 0 := by
  let z : Direction R := Fin.snoc q (fun _ => 1)
  have eq : firstFour z = q := by funext i; simp [firstFour,z]
  have nz : form z (velocityRow z extra) (velocityRow z (pad a)) ≠ 0 := by
    rw [pad_det,eq]
    apply mul_ne_zero _ hq
    change z (Fin.last 4) 0 ≠ 0
    rw [show z (Fin.last 4) = (fun _ => 1) from Fin.snoc_last _ _]
    exact one_ne_zero
  obtain ⟨j,hj⟩ := velocity_transfer h extra (pad a) nz
  rw [pad_det] at hj
  exact ⟨j,(mul_ne_zero_iff.mp hj).2⟩
end Rigidity.Star
