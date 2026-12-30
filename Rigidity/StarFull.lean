import Rigidity.StarSigns
open Matrix Finset
noncomputable section
namespace Rigidity.Star
variable {R : Type} [Field R]

def dotRow (g a : Direction R) : Row R := fun i => ∑ k, a i k * g i k
def relative (a : Direction R) (i : Fin 4) (k : Fin 3) := a i.succ k - a 0 k
def offset (g a : Direction R) : Row R := ∑ k, a 0 k • col g k

lemma dot_decomp (g a : Direction R) :
    dotRow g a = velocityRow g (relative a) + offset g a := by
  funext i
  induction i using Fin.cases with
  | zero =>
    simp [dotRow,velocityRow,offset,Finset.sum_apply,block,col]
  | succ i =>
    rw [Pi.add_apply,row_value]
    simp [dotRow,relative,offset,Finset.sum_apply,col,sub_mul,Finset.sum_sub_distrib]

lemma offset_zero (g a : Direction R) (b : Row R) : form g (offset g a) b = 0 := by
  unfold offset
  rw [form_sum]
  exact sum_eq_zero fun k _ => by rw [scale,kernel,mul_zero]

def full (g a b : Direction R) := form g (dotRow g a) (dotRow g b)

lemma full_eq (g a b : Direction R) :
    full g a b = form g (velocityRow g (relative a)) (velocityRow g (relative b)) := by
  unfold full
  rw [dot_decomp,dot_decomp g b,add,offset_zero,add_zero,addR,
    swap g (offset g b),offset_zero,neg_zero,add_zero]

theorem full_transfer {g : Kept → Direction R} (h : (certificate g).det ≠ 0)
    (a b q : Direction R) (hq : full q a b ≠ 0) :
    ∃ j, full (g j) a b ≠ 0 := by
  simp only [full_eq] at hq ⊢
  exact velocity_transfer ((certificate_iff g).mpr h) _ _ hq

def liftMap (q : Equiv.Perm (Fin 3)) : Fin 5 → Fin 5 :=
  Fin.cons 0 (Fin.cons 1 (fun i : Fin 3 => (q i).succ.succ))

lemma lift_inv (q : Equiv.Perm (Fin 3)) : Function.LeftInverse (liftMap q.symm) (liftMap q) := by
  intro i
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ k => simp [liftMap]

def liftPerm (q : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  ⟨liftMap q,liftMap q.symm,lift_inv q,lift_inv q.symm⟩

def permute (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 3)) (g : Direction R) :
    Direction R := fun i k => g (p i) (q k)

omit [Field R] in
lemma mat_tail (g : Direction R) (a b : Row R) (i : Fin 3) (j : Fin 5) :
    mat g a b i.succ.succ j = g j i := by fin_cases i <;> rfl

theorem full_permute (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 3))
    (g a b : Direction ℝ) :
    |full (permute p q g) (permute p q a) (permute p q b)| = |full g a b| := by
  let G := permute p q g
  have e : mat G (dotRow G (permute p q a)) (dotRow G (permute p q b)) =
      (mat g (dotRow g a) (dotRow g b)).submatrix (liftPerm q) p := by
    ext i j
    induction i using Fin.cases with
    | zero => exact Equiv.sum_comp q (fun k => a (p j) k * g (p j) k)
    | succ i =>
      induction i using Fin.cases with
      | zero => exact Equiv.sum_comp q (fun k => b (p j) k * g (p j) k)
      | succ k =>
        rw [mat_tail,submatrix_apply,show liftPerm q k.succ.succ = (q k).succ.succ by
          change liftMap q k.succ.succ = (q k).succ.succ
          simp [liftMap],mat_tail]
        rfl
  unfold full form
  rw [show permute p q g = G from rfl,e,abs_det_submatrix_equiv_equiv]
end Rigidity.Star
