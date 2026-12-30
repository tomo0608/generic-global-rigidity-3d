import Rigidity.Euclidean3.Complexity.Programs.PolyRecursion

/-! Concatenation and slicing of binary words. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}
variable {f g : Args m → Word}

theorem Computes.reverseAppend (hf : Computes f) (hg : Computes g) :
    Computes (fun x => (f x).reverse ++ g x) := by
  obtain ⟨p,hp⟩ := hf.length
  obtain ⟨q,hq⟩ := hg.length
  let F := fun x i => ((f x).take i).reverse ++ g x
  have hi : Computes (fun x => F x 0) := hg.congr (by simp [F])
  have hdrop := hf.weaken.weaken.drop (proj 0)
  have acc := proj (1 : Fin (m+2))
  have hs := hdrop.branch acc (acc.prefix false) (acc.prefix true)
  have small : ∀ x i, i ≤ (f x).length → (F x i).length ≤ (p+q).eval (size x) := by
    intro x i _
    simp only [F,List.length_append,List.length_reverse,List.length_take,eval_add]
    exact Nat.add_le_add ((min_le_right _ _).trans (hp x)) (hq x)
  have h := hf.recIndex F hi hs (p+q) small
  suffices Computes (fun x => F x (f x).length) from this.congr (by simp [F])
  apply h
  intro x i il
  simp only [Fin.tail_cons,Fin.cons_zero,List.length_replicate,List.drop_eq_getElem_cons il]
  have accEq : (Fin.cons (List.replicate i true) (Fin.cons (F x i) x) : Args (m+2)) 1 =
      F x i := by
    change (Fin.cons (List.replicate i true) (Fin.cons (F x i) x) : Args (m+2))
      (Fin.succ 0) = F x i
    simp
  simp only [accEq,F,List.take_succ_eq_append_getElem il,List.reverse_append,
    List.reverse_singleton,List.singleton_append,List.cons_append]
  cases (f x)[i] <;> rfl

theorem Computes.reverse (hf : Computes f) :
    Computes (fun x => (f x).reverse) :=
  (hf.reverseAppend (const [])).congr (by simp)

theorem Computes.append (hf : Computes f) (hg : Computes g) :
    Computes (fun x => f x ++ g x) :=
  (hf.reverse.reverseAppend hg).congr (by simp)

theorem Computes.take (hf : Computes f) (hg : Computes g) :
    Computes (fun x => (f x).take (g x).length) := by
  apply (hf.reverse.drop (hf.drop hg)).reverse.congr
  intro x
  rw [List.length_drop,List.drop_reverse,List.reverse_reverse]
  by_cases le : (g x).length ≤ (f x).length
  · rw [show (f x).length - ((f x).length - (g x).length) = (g x).length by omega]
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le),Nat.sub_zero,List.take_length,
    List.take_of_length_le (by omega)]

theorem Computes.unaryAdd (hf : Computes f) (hg : Computes g) :
    Computes (fun x => List.replicate ((f x).length + (g x).length) true) :=
  (hf.append hg).unaryLength.congr (by simp)

theorem Computes.unarySub (hf : Computes f) (hg : Computes g) :
    Computes (fun x => List.replicate ((f x).length - (g x).length) true) :=
  (hf.drop hg).unaryLength.congr (by simp)

end Rigidity.E3.Poly
