import Rigidity.StarSpan
open Matrix
noncomputable section
namespace Rigidity.Star
variable {R : Type} [CommRing R]

def triple (a b c : Fin 3 → R) :=
  a 0 * (b 1*c 2 - b 2*c 1) + a 1 * (b 2*c 0 - b 0*c 2) +
  a 2 * (b 0*c 1 - b 1*c 0)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
lemma minor12 (g : Direction R) (k l : Fin 3) :
    minor g 1 2 k l = (triple (g 0) (g 3) (g 4) * g 1 k * g 2 l) := by
  unfold minor form
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,mat,block,Pi.single_apply]
  rw [det_succ_row_zero]
  simp +decide [Fin.sum_univ_succ,Matrix.submatrix_apply,Pi.single_apply]
  change (g 1 k * (g 2 l * (Matrix.of fun i j : Fin 3 => g (![0,3,4] j) i).det)) = _
  rw [det_fin_three]
  simp [triple]
  ring

lemma minor13 (g : Direction R) (k l : Fin 3) :
    minor g 1 3 k l = -(triple (g 0) (g 2) (g 4) * g 1 k * g 3 l) := by
  unfold minor form
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,mat,block,Pi.single_apply]
  rw [det_succ_row_zero]
  simp +decide [Fin.sum_univ_succ,Matrix.submatrix_apply,Pi.single_apply]
  change (g 1 k * (g 3 l * (Matrix.of fun i j : Fin 3 => g (![0,2,4] j) i).det)) = _
  rw [det_fin_three]
  simp [triple]
  ring

lemma minor14 (g : Direction R) (k l : Fin 3) :
    minor g 1 4 k l = (triple (g 0) (g 2) (g 3) * g 1 k * g 4 l) := by
  unfold minor form
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,mat,block,Pi.single_apply]
  rw [det_succ_row_zero]
  simp +decide [Fin.sum_univ_succ,Matrix.submatrix_apply,Pi.single_apply]
  change (g 1 k * (g 4 l * (Matrix.of fun i j : Fin 3 => g (![0,2,3] j) i).det)) = _
  rw [det_fin_three]
  simp [triple]
  ring

lemma minor23 (g : Direction R) (k l : Fin 3) :
    minor g 2 3 k l = (triple (g 0) (g 1) (g 4) * g 2 k * g 3 l) := by
  unfold minor form
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,mat,block,Pi.single_apply]
  rw [det_succ_row_zero]
  simp +decide [Fin.sum_univ_succ,Matrix.submatrix_apply,Pi.single_apply]
  change (g 2 k * (g 3 l * (Matrix.of fun i j : Fin 3 => g (![0,1,4] j) i).det)) = _
  rw [det_fin_three]
  simp [triple]
  ring

lemma minor24 (g : Direction R) (k l : Fin 3) :
    minor g 2 4 k l = -(triple (g 0) (g 1) (g 3) * g 2 k * g 4 l) := by
  unfold minor form
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,mat,block,Pi.single_apply]
  rw [det_succ_row_zero]
  simp +decide [Fin.sum_univ_succ,Matrix.submatrix_apply,Pi.single_apply]
  change (g 2 k * (g 4 l * (Matrix.of fun i j : Fin 3 => g (![0,1,3] j) i).det)) = _
  rw [det_fin_three]
  simp [triple]
  ring

lemma minor34 (g : Direction R) (k l : Fin 3) :
    minor g 3 4 k l = (triple (g 0) (g 1) (g 2) * g 3 k * g 4 l) := by
  unfold minor form
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,mat,block,Pi.single_apply]
  rw [det_succ_row_zero]
  simp +decide [Fin.sum_univ_succ,Matrix.submatrix_apply,Pi.single_apply]
  change (g 3 k * (g 4 l * (Matrix.of fun i j : Fin 3 => g (![0,1,2] j) i).det)) = _
  rw [det_fin_three]
  simp [triple]
  ring

end Rigidity.Star
