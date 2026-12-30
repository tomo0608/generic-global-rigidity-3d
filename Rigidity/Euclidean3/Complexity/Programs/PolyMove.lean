import Rigidity.Euclidean3.Complexity.Programs.PolyBranch

/-! Move the new accumulator value from the destination of a step to
the old accumulator stack. Two reversals restore the bit order. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}

def move (d r o : K) := (reverse d r).seq (reverse r o)

def round (A : Block K) (d r o : K) := (A.seq (discard o)).seq (move d r o)

variable [DecidableEq K] {d r o : K} {s : Stacks K}

theorem run_move (dr : d ≠ r) (ro : r ≠ o) (ne : d ≠ o) (sr : s r = []) (so : s o = []) :
    Run (move d r o) (6 * (s d).length + 4) s
      (Function.update (Function.update s d []) o (s d)) := by
  obtain ⟨y,a,yd,yr,eq⟩ := reverse_spec dr s
  obtain ⟨z,b,zr,zo,eq'⟩ := reverse_spec ro y
  have same : z = Function.update (Function.update s d []) o (s d) := by
    funext i
    by_cases io : i = o
    · subst i; simp [zo,yr,sr,eq o ne.symm ro.symm,so]
    rw [Function.update_of_ne io]
    by_cases id : i = d
    · subst i; simp [eq' d dr ne,yd]
    rw [Function.update_of_ne id]
    by_cases ir : i = r
    · rw [ir,zr,sr]
    exact (eq' i ir io).trans (eq i id ir)
  rw [← same]
  exact (a.seq b).mono (by rw [yr,sr,List.append_nil,List.length_reverse]; omega)

theorem run_round {A : Block K} {t : ℕ} {w : Word}
    (dr : d ≠ r) (ro : r ≠ o) (ne : d ≠ o) (sd : s d = []) (sr : s r = [])
    (e : Run A t s (Function.update s d w)) :
    Run (round A d r o) (t + ((s o).length + 2) + (6*w.length + 4)) s
      (Function.update s o w) := by
  let y := Function.update s d w
  let z := Function.update y o []
  have ey : y o = s o := Function.update_of_ne ne.symm _ _
  have er : z r = [] := by simp [z,y,ro,dr.symm,sr]
  have eo : z o = [] := Function.update_self _ _ _
  have ed : z d = w := by simp [z,y,ne]
  have restore : Function.update (Function.update z d []) o w = Function.update s o w := by
    unfold z y
    rw [Function.update_comm ne.symm,Function.update_idem,Function.update_idem,← sd,
      Function.update_eq_self]
  have m := run_move dr ro ne er eo
  rw [ed,restore] at m
  have g := run_discard y o
  rw [ey] at g
  exact (e.seq g).seq m

def loaded (s : Stacks K) (o c : K) (w xs : Word) : Stacks K :=
  Function.update (Function.update s o w) c xs

theorem run_iterations {c : K} (co : c ≠ o) (sc : s c = []) (A : Block K) (cost n : ℕ)
    (val : ℕ → Word) (step : ∀ i, i < n → ∀ xs,
      Run A cost (loaded s o c (val i) xs) (loaded s o c (val (i+1)) xs))
    (i : ℕ) (xs : Word) (len : i + xs.length = n) :
    Run (loop c (fun _ => A)) ((1+cost) * xs.length + 2)
      (loaded s o c (val i) xs) (Function.update s o (val n)) := by
  induction xs generalizing i with
  | nil =>
    have eq : i = n := by simpa using len
    have emp : Function.update s o (val n) c = [] := by simp [co,sc]
    have id : loaded s o c (val n) [] = Function.update s o (val n) := by
      unfold loaded
      rw [← emp,Function.update_eq_self]
    rw [eq,id]
    exact run_empty _ emp
  | cons b xs ih =>
    rw [List.length_cons] at len
    have head : loaded s o c (val i) (b :: xs) c = b :: xs := Function.update_self _ _ _
    have e : Run A cost (Function.update (loaded s o c (val i) (b :: xs)) c xs)
        (loaded s o c (val (i+1)) xs) := by
      unfold loaded
      rw [Function.update_idem]
      exact step i (by omega) xs
    exact (Run.loop_step (body := fun _ => A) head e (ih (i+1) (by omega))).mono
      (by rw [List.length_cons,Nat.mul_succ]; omega)

end Rigidity.E3.Poly
