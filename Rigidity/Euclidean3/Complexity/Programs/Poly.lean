import Rigidity.Euclidean3.Complexity.Programs.PolyComposition

/-! A canonical standalone machine on a finite sum of input stacks
and scratch stacks. All stacks except the designated result are empty
at halt. The transition from a reusable routine includes cleanup. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

theorem Computes.machine {f : Args m → Word} (h : Computes f) :
    ∃ (k l : ℕ) (P : Program (Fin m ⊕ Fin k) (Fin l)) (b : Polynomial ℕ), ∀ x,
      ∃ t ≤ b.eval (∑ i, (x i).length),
        Exec P.code t (some P.start) (Sum.elim x (fun _ => [])) none (single P.output (f x)) := by
  obtain ⟨k,b,c⟩ := h
  let K := Fin m ⊕ Fin (k+1)
  let a : Fin m → K := Sum.inl
  let o : K := Sum.inr 0
  let R : Finset K := univ.image (fun i : Fin k => Sum.inr i.succ)
  have lay : Layout a o R := by constructor <;> simp [a,o,K,R]
  have cap : k ≤ R.card := by
    rw [show R = _ from rfl,card_image_of_injective _ (by intro i j; simp [K])]
    simp
  obtain ⟨A,r⟩ := c a o R lay cap
  let ks := (univ.erase o).toList
  let Q := (A.program o o).chain (clear o ks)
  let e := Fintype.equivFin (A.Label ⊕ ClearLabels ks)
  let P : Program K (Fin (Fintype.card (A.Label ⊕ ClearLabels ks))) :=
    ⟨o,o,e Q.start,fun j => (Q.code (e.symm j)).link e none⟩
  refine ⟨k+1,_,P,b + C ks.length * (X + b + C 2) + 1,fun x => ?_⟩
  let s : Stacks K := Sum.elim x (fun _ => [])
  let z := Function.update s o (f x)
  have ready : Ready o R s := by simp [Ready,s,o,R,K]
  obtain ⟨t,ht,call⟩ := r s ready
  change t ≤ b.eval (size x) at ht
  change Exec (A.program o o).code t (some (A.program o o).start) s none z at call
  have small (i : K) : (s i).length ≤ size x := by
    cases i with
    | inl i => exact size_le x i
    | inr i => exact Nat.zero_le _
  have height (i : K) : (z i).length ≤ size x + b.eval (size x) :=
    (call.height i).trans (Nat.add_le_add (small i) ht)
  obtain ⟨u,hu,clean⟩ := clear_exec o ks z _ height
  have eq : eraseMany ks z = single o (f x) := by
    funext i
    by_cases io : i = o <;> simp [eraseMany,ks,single,z,io]
  rw [eq] at clean
  have run := Exec.chain (P := A.program o o) (Q := clear o ks) call clean
  have step (i) : P.code (e i) = (Q.code i).link e none := by simp [P]
  refine ⟨t+u,?_,run.link e none step⟩
  change t+u ≤ (b + C ks.length * (X + b + C 2) + 1).eval (size x)
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_one]
  omega


end Rigidity.E3.Poly
