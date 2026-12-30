import Rigidity.Euclidean3.Complexity.Programs.PolyAppend

/-! Enumerate a bounded range in ascending order, producing one variable
length word per index. The bound on the partial output is automatic. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

theorem Computes.flatMapRange {w : Args m → Word} {f : Args (m+1) → Word}
    (hw : Computes w) (hf : Computes f) :
    Computes (fun x => (List.range (w x).length).flatMap
      (fun i => f (Fin.cons (List.replicate i true) x))) := by
  obtain ⟨p,hp⟩ := hw.length
  obtain ⟨q,hq⟩ := hf.length
  let val := fun x i => f (Fin.cons (List.replicate i true) x)
  let F := fun x n => (List.range n).flatMap (val x)
  have succ (x) (i) : F x (i+1) = F x i ++ val x i := by
    simp [F,List.range_succ]
  have small (x) (i) (le : i ≤ (w x).length) :
      (F x i).length ≤ (p * q.comp (p + X)).eval (size x) := by
    let n := size x
    have len (j) (jle : j ≤ (w x).length) :
        (F x j).length ≤ j * q.eval (p.eval n + n) := by
      induction j with
      | zero => simp [F]
      | succ j ih =>
        have bound : (val x j).length ≤ q.eval (p.eval n + n) := by
          apply (hq _).trans
          apply mono
          rw [size_cons,List.length_replicate]
          exact Nat.add_le_add_right ((Nat.le_of_succ_le jle).trans (hp x)) _
        rw [succ,List.length_append,Nat.succ_mul]
        exact Nat.add_le_add (ih (Nat.le_of_succ_le jle)) bound
    simp only [eval_mul,eval_comp,eval_add,eval_X]
    exact (len i le).trans (Nat.mul_le_mul_right _ (le.trans (hp x)))
  let rest := fun z : Args (m+2) => Fin.tail (Fin.tail z)
  have hv := hf.cons (proj (0 : Fin (m+2))) (g := rest) (fun i => proj i.succ.succ)
  have hs := (proj (Fin.succ (0 : Fin (m+1)))).append hv
  refine hw.recIndex F (const []) hs (p * q.comp (p+X)) small ?_
  intro x i _
  rw [succ]
  simp only [Fin.cons_zero,Fin.cons_succ,rest,Fin.tail_cons,val]

theorem Computes.unaryMul {f g : Args m → Word} (hf : Computes f) (hg : Computes g) :
    Computes (fun x => List.replicate ((f x).length * (g x).length) true) := by
  apply (hf.flatMapRange hg.unaryLength.weaken).congr
  intro x
  simp only [Fin.tail_cons]
  generalize (f x).length = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih,Nat.succ_mul,List.replicate_add]
    simp

end Rigidity.E3.Poly
