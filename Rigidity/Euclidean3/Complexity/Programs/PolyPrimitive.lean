import Rigidity.Euclidean3.Complexity.Programs.PolyLoop

/-! Basic polynomial-time functions on words. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}
variable {f : Args m → Word}

theorem proj (i : Fin m) : Computes (fun x : Args m => x i) := by
  refine ⟨1,C 8 * X + C 4,?_⟩
  intro K _ _ a o R lay big
  obtain ⟨k,hk⟩ := card_pos.mp big
  have ka : k ≠ a i := fun e => lay.input i (e ▸ hk)
  have ko : k ≠ o := fun e => lay.fresh (e ▸ hk)
  refine ⟨copy (a i) o k,fun s ready => ?_⟩
  apply (copy_spec ka ko (lay.out i) (ready.2 k hk) ready.1).mono
  rw [eval_add,eval_mul,eval_X,eval_C,eval_C]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (size_le (read a s) i)) _

theorem Computes.prefix (h : Computes f) (b : Bool) : Computes (fun x => b :: f x) := by
  obtain ⟨k,p,c⟩ := h
  refine ⟨k,p+C 2,?_⟩
  intro K _ _ a o R lay big
  obtain ⟨A,e⟩ := c a o R lay big
  refine ⟨A.seq (push o b),fun s ready => ?_⟩
  have r := (e s ready).seq (run_push _ o b)
  simpa only [eval_add,eval_C,Function.update_self,Function.update_idem] using r

theorem Computes.tail (h : Computes f) : Computes (fun x => (f x).tail) := by
  obtain ⟨k,p,c⟩ := h
  refine ⟨k,p+C 2,?_⟩
  intro K _ _ a o R lay big
  obtain ⟨A,e⟩ := c a o R lay big
  refine ⟨A.seq (pop o),fun s ready => ?_⟩
  have r := (e s ready).seq (run_pop _ o)
  simpa only [eval_add,eval_C,Function.update_self,Function.update_idem] using r

theorem const (w : Word) : Computes (fun _ : Args m => w) := by
  induction w with
  | nil =>
    refine ⟨0,1,?_⟩
    intro K _ _ a o R _ _
    refine ⟨skip K,fun s ready => ?_⟩
    rw [← ready.1,Function.update_eq_self,eval_one]
    exact run_skip _
  | cons b w ih => exact ih.prefix b

lemma Costed.length_at {p : Polynomial ℕ} {k : ℕ} (h : Costed f k p)
    (x : Args m) : (f x).length ≤ p.eval (size x) := by
  let K := Fin m ⊕ Option (Fin k)
  let a : Fin m → K := Sum.inl
  let o : K := Sum.inr none
  let R : Finset K := univ.image (fun i : Fin k => Sum.inr (some i))
  have lay : Layout a o R := by constructor <;> simp [K,a,o,R]
  have cap : k ≤ R.card := by
    rw [show R = _ from rfl,card_image_of_injective _ (by intro i j h; cases h; rfl)]
    simp
  obtain ⟨A,g⟩ := h a o R lay cap
  let s : Stacks K := Sum.elim x (fun _ => [])
  have ready : Ready o R s := by simp [Ready,s,o,R,K]
  have e := (g s ready).height o
  rw [Function.update_self,ready.1,List.length_nil,Nat.zero_add] at e
  exact e

theorem Computes.length {f : Args m → Word} (h : Computes f) :
    ∃ b : Polynomial ℕ, ∀ x, (f x).length ≤ b.eval (size x) := by
  obtain ⟨_,b,c⟩ := h
  exact ⟨b,c.length_at⟩

end Rigidity.E3.Poly
