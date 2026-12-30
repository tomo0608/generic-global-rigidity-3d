import Rigidity.Euclidean3.Complexity.Programs.PolyIterate

/-! Unary lengths and truncation, together with substitution on the first
argument of a function. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

variable {f g : Args m → Word}

theorem Computes.congr (hf : Computes f) (h : ∀ x, f x = g x) : Computes g :=
  funext h ▸ hf

theorem Computes.weaken (hf : Computes f) : Computes (fun x : Args (m+1) => f (Fin.tail x)) :=
  hf.comp (g := fun i x => x i.succ) (fun i => proj i.succ)

theorem Computes.cons {F : Args (m+1) → Word} {f : Args n → Word} {g : Args n → Args m}
    (h : Computes F) (hf : Computes f) (hg : ∀ i, Computes (fun x => g x i)) :
    Computes (fun x => F (Fin.cons (f x) (g x))) := by
  refine h.comp (m := n) (g := fun i x => (Fin.cons (f x) (g x) : Args (m+1)) i) ?_
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ j => simpa using hg j

lemma iter_tail (w : Word) (i : ℕ) : List.tail^[i] w = w.drop i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,List.tail_drop]

lemma iter_prefix (b : Bool) (i : ℕ) : (fun v : Word => b :: v)^[i] [] = List.replicate i b := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,List.replicate_succ]

theorem Computes.drop (hf : Computes f) (hg : Computes g) :
    Computes (fun x => (f x).drop (g x).length) := by
  obtain ⟨b,hb⟩ := hf.length
  have h : Computes (fun x => List.tail^[(g x).length] (f x)) := by
    apply hf.iterate hg (step := fun x => (x 0).tail) (proj 0).tail b
    intro x i _
    change (List.tail^[i] (f x)).length ≤ _
    rw [iter_tail,List.length_drop]
    exact (Nat.sub_le _ _).trans (hb x)
  exact h.congr (fun x => iter_tail _ _)

theorem Computes.replicate (hf : Computes f) (b : Bool) :
    Computes (fun x => List.replicate (f x).length b) := by
  obtain ⟨p,hp⟩ := hf.length
  have h : Computes (fun x => (fun v : Word => b :: v)^[(f x).length] []) := by
    apply (const []).iterate hf (step := fun x => b :: x 0) ((proj 0).prefix b) p
    intro x i hi
    change ((fun v : Word => b :: v)^[i] []).length ≤ _
    rw [iter_prefix,List.length_replicate]
    exact hi.trans (hp x)
  exact h.congr (fun x => iter_prefix _ _)

theorem Computes.unaryLength (hf : Computes f) :
    Computes (fun x => List.replicate (f x).length true) := hf.replicate true

end Rigidity.E3.Poly
