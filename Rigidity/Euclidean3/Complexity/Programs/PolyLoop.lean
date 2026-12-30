import Rigidity.Euclidean3.Complexity.Programs.PolyCore

/-! A pop loop has two exits from its test, one to a bit-indexed body
and one to the final halt. A body may itself contain loops. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

def loop (k : K) (body : Bool → Block K) : Block K where
  Label := Bool ⊕ (Σ b, (body b).Label)
  start := .inl false
  code
    | .inl false => .pop k (fun x => x.elim (.inl true) (fun b => .inr ⟨b,(body b).start⟩))
    | .inl true => .halt
    | .inr ⟨b,j⟩ => ((body b).code j).link (fun i => .inr ⟨b,i⟩) (some (.inl false))

def reverse (k a : K) : Block K := loop k (push a)

def duplicate (k a o : K) : Block K := loop k (fun b => (push a b).seq (push o b))

variable [DecidableEq K] {k a o : K} {s y z : Stacks K} {u t : ℕ}

lemma run_empty (body : Bool → Block K) (h : s k = []) : Run (loop k body) 2 s s := by
  refine ⟨2,le_rfl,?_⟩
  have eq : Function.update s k [] = s := by rw [← h,Function.update_eq_self]
  simp [Exec,loop,run,step,Instr.act,h,eq]

lemma Run.loop_step {body : Bool → Block K} {b : Bool} {xs : Word} (h : s k = b :: xs)
    (e : Run (body b) t (Function.update s k xs) y) (r : Run (loop k body) u y z) :
    Run (loop k body) (1 + t + u) s z := by
  obtain ⟨d,hd,ex⟩ := e
  obtain ⟨l,hl,rest⟩ := r
  have start : Exec (loop k body).code 1 (some (loop k body).start) s
      (some (Sum.inr ⟨b,(body b).start⟩)) (Function.update s k xs) := by
    simp [Exec,loop,run,step,Instr.act,h]
  have part := ex.link (dest := (loop k body).code) (fun j => Sum.inr ⟨b,j⟩)
    (some (loop k body).start) (fun _ => rfl)
  exact ⟨1+d+l,by omega,(start.trans part).trans rest⟩

lemma reverse_spec (ne : k ≠ a) (s : Stacks K) :
    ∃ y, Run (reverse k a) (3 * (s k).length + 2) s y ∧
      y k = [] ∧ y a = (s k).reverse ++ s a ∧ ∀ i, i ≠ k → i ≠ a → y i = s i := by
  generalize h : s k = xs
  induction xs generalizing s with
  | nil => exact ⟨s,run_empty _ h,h,by simp,fun _ _ _ => rfl⟩
  | cons b xs ih =>
    let r := Function.update s k xs
    let u := Function.update r a (b :: r a)
    have hk : u k = xs := by simp [u,r,ne]
    obtain ⟨y,e,x,q,d⟩ := ih u hk
    refine ⟨y,?_,x,?_,?_⟩
    · have f : Run (push a b) 2 r u := run_push _ _ _
      exact (Run.loop_step h f e).mono (by simp; omega)
    · simpa [u,r,ne.symm] using q
    intro i ik ia
    simpa [u,r,ik,ia] using d i ik ia

lemma duplicate_spec (ka : k ≠ a) (ko : k ≠ o) (ao : a ≠ o) (s : Stacks K) :
    ∃ y, Run (duplicate k a o) (5 * (s k).length + 2) s y ∧ y k = [] ∧
      y a = (s k).reverse ++ s a ∧ y o = (s k).reverse ++ s o ∧
      ∀ i, i ≠ k → i ≠ a → i ≠ o → y i = s i := by
  generalize h : s k = xs
  induction xs generalizing s with
  | nil => exact ⟨s,run_empty _ h,h,by simp,by simp,fun _ _ _ _ => rfl⟩
  | cons b xs ih =>
    let r := Function.update s k xs
    let u := Function.update r a (b :: r a)
    let v := Function.update u o (b :: u o)
    have hk : v k = xs := by simp [v,u,r,ka,ko]
    obtain ⟨y,e,x,q,p,d⟩ := ih v hk
    refine ⟨y,?_,x,?_,?_,?_⟩
    · have f : Run ((push a b).seq (push o b)) 4 r v :=
        (run_push r a b).seq (run_push u o b)
      exact (Run.loop_step (body := fun b => (push a b).seq (push o b)) h f e).mono
        (by simp; omega)
    · simpa [v,u,r,ao,ka.symm] using q
    · simpa [v,u,r,ao.symm,ko.symm] using p
    intro i ik ia io
    simpa [v,u,r,ik,ia,io] using d i ik ia io

def copy (a o k : K) := (reverse a k).seq (duplicate k a o)

lemma copy_spec (ka : k ≠ a) (ko : k ≠ o) (ao : a ≠ o) (empty : s k = []) (out : s o = []) :
    Run (copy a o k) (8 * (s a).length + 4) s (Function.update s o (s a)) := by
  obtain ⟨r,e,ra,rk,eq⟩ := reverse_spec ka.symm s
  obtain ⟨y,d,yk,ya,yo,ey⟩ := duplicate_spec ka ko ao r
  have same : y = Function.update s o (s a) := by
    funext i
    by_cases io : i = o
    · subst i; rw [Function.update_self]; simp [yo,rk,empty,eq o ao.symm ko.symm,out]
    rw [Function.update_of_ne io]
    by_cases ik : i = k
    · rw [ik,yk,empty]
    by_cases ia : i = a
    · simp [ia,ya,rk,empty,ra]
    exact (ey i ik ia io).trans (eq i ia ik)
  rw [← same]
  exact (e.seq d).mono (by rw [rk,empty,List.append_nil,List.length_reverse]; omega)

end Rigidity.E3.Poly
