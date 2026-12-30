import Rigidity.Euclidean3.Complexity.Programs.Poly

/-! Inspect the top of a stack, restore it, and execute the selected block.
The selector works even when the tested input is also the desired output. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

def inspect (k : K) (body : Option Bool → Block K) : Block K where
  Label := Unit ⊕ (Σ b, (body b).Label)
  start := .inl ()
  code
    | .inl _ => .pop k (fun b => .inr ⟨b,(body b).start⟩)
    | .inr ⟨b,j⟩ => ((body b).code j).link (fun i => .inr ⟨b,i⟩) none

def test (k : K) (body : Option Bool → Block K) : Block K :=
  inspect k (fun b => (b.elim (skip K) (push k)).seq (body b))

variable [DecidableEq K] {k : K} {s y : Stacks K} {t : ℕ} {body : Option Bool → Block K}

lemma run_inspect {b : Option Bool} (h : (s k).head? = b)
    (e : Run (body b) t (Function.update s k (s k).tail) y) :
    Run (inspect k body) (1+t) s y := by
  obtain ⟨r,hr,ex⟩ := e
  have start : Exec (inspect k body).code 1 (some (inspect k body).start) s
      (some (Sum.inr ⟨b,(body b).start⟩)) (Function.update s k (s k).tail) := by
    subst b
    rfl
  have part := ex.link (dest := (inspect k body).code) (fun i => Sum.inr ⟨b,i⟩) none (fun _ => rfl)
  exact ⟨1+r,by omega,start.trans part⟩

lemma run_test (e : Run (body (s k).head?) t s y) : Run (test k body) (3+t) s y := by
  have res : Run ((s k).head?.elim (skip K) (push k)) 2 (Function.update s k (s k).tail) s := by
    cases eq : s k with
    | nil =>
      have u : Function.update s k [] = s := by rw [← eq,Function.update_eq_self]
      simpa [u] using ((run_skip s).mono (show 1 ≤ 2 by decide))
    | cons b xs =>
      have p := run_push (Function.update s k xs) k b
      rw [Function.update_self,Function.update_idem,← eq,Function.update_eq_self] at p
      exact p
  unfold test
  rw [show 3+t = 1+(2+t) by omega]
  apply run_inspect rfl
  exact res.seq e

def selectIndex : Option Bool → Fin 4
  | none => 1
  | some false => 2
  | some true => 3

theorem selector : Computes (fun x : Args 4 => x (selectIndex (x 0).head?)) := by
  refine ⟨1,C 3 + (C 8 * X + C 4),?_⟩
  intro K _ _ a o R lay big
  obtain ⟨k,hk⟩ := card_pos.mp big
  let body := fun b => copy (a (selectIndex b)) o k
  refine ⟨test (a 0) body,fun s ready => ?_⟩
  let i := selectIndex (s (a 0)).head?
  have ka : k ≠ a i := fun e => lay.input i (e ▸ hk)
  have ko : k ≠ o := fun e => lay.fresh (e ▸ hk)
  have e := copy_spec ka ko (lay.out i) (ready.2 k hk) ready.1
  apply (run_test (body := body) (k := a 0) e).mono
  simp only [eval_add,eval_mul,eval_X,eval_C]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (size_le (read a s) i)) _) _

theorem Computes.branch {f e z u : Args m → Word}
    (hf : Computes f) (he : Computes e) (hz : Computes z) (hu : Computes u) :
    Computes (fun x => match f x with
      | [] => e x
      | false :: _ => z x
      | true :: _ => u x) := by
  let g : Fin 4 → Args m → Word := ![f,e,z,u]
  have hg : ∀ i, Computes (g i) := by
    intro i
    fin_cases i
    · exact hf
    · exact he
    · exact hz
    · exact hu
  have h := selector.comp hg
  convert h using 1
  funext x
  change _ = g (selectIndex (f x).head?) x
  cases f x with
  | nil => rfl
  | cons b w => cases b <;> rfl

end Rigidity.E3.Poly
