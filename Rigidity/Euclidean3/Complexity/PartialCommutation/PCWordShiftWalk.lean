import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordCoeff

/-! Coefficient extraction for reversed words. The shift runs from
state length down to zero. Reading the entry ending at state j extracts
the coefficient of the suffix obtained by dropping j letters. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.PC.WordShift
variable {ι α : Type} [Fintype α] (R : Matrix ι ι ℚ) (X : α → Matrix ι ι ℚ) (w : List α)

def entry (w : List α) (i : α) (x y : ℕ) : ℚ :=
  if h : y < w.length then if x = y + 1 ∧ i = w[y] then 1 else 0 else 0

def walk : Matrix (ι × Fin (w.length+1)) (ι × Fin (w.length+1)) ℚ :=
  .of fun a b => (if a.2 = b.2 then R a.1 b.1 else 0) +
    ∑ i, X i a.1 b.1 * entry w i a.2.val b.2.val

lemma walk_last (a b : ι) (x : Fin (w.length+1)) :
    walk R X w (a,x) (b,Fin.last _) = if x = Fin.last _ then R a b else 0 := by
  simp [walk,entry]

lemma walk_succ (a b : ι) (x : Fin (w.length+1)) (y : Fin w.length) :
    walk R X w (a,x) (b,y.castSucc) = (if x = y.castSucc then R a b else 0) +
      if x = y.succ then X w[y.val] a b else 0 := by
  unfold walk
  rw [of_apply]
  congr 1
  by_cases h : x = y.succ
  · subst x; simp [entry,y.isLt,mul_ite]
  have ne : x.val ≠ y.val + 1 := fun e => h (Fin.ext e)
  simp [entry,h,y.isLt,ne]

variable [Fintype ι] [DecidableEq ι]

lemma walk_pow (t : ℕ) (a b : ι) (y : Fin (w.length+1)) :
    (walk R X w ^ t) (a,Fin.last _) (b,y) = wordCoeff R X t (w.drop y.val) a b := by
  induction t generalizing b y with
  | zero =>
    rw [pow_zero,one_apply]
    cases y using Fin.lastCases with
    | last => simp [wordCoeff,one_apply]
    | cast y =>
      have h : Fin.last w.length ≠ y.castSucc := (Fin.castSucc_lt_last y).ne'
      rw [show y.castSucc.val = y.val from rfl,List.drop_eq_getElem_cons y.isLt,wordCoeff]
      simp [h]
  | succ t ih =>
    rw [pow_succ,Matrix.mul_apply,Fintype.sum_prod_type]
    cases y using Fin.lastCases with
    | last =>
      simp only [walk_last,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,ih,Fin.val_last,
        List.drop_length,wordCoeff,Matrix.mul_apply]
    | cast y =>
      simp only [walk_succ,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
        mem_univ,if_true,ih,show y.castSucc.val = y.val from rfl,Fin.val_succ,
        List.drop_eq_getElem_cons y.isLt,wordCoeff,Matrix.add_apply,Matrix.mul_apply]

end Rigidity.E3.PC.WordShift
