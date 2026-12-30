import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRat

/-! A list of variable-width words. Every field carries a unary bit length
and a separator. Skipping fields is bounded iteration on a shrinking suffix. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def frame (w : Word) : Word := header w.length ++ w

def fields (n : ℕ) (f : ℕ → Word) : Word := enumerate n (fun i => frame (f i))

def skipFields (n : ℕ) (w : Word) : Word := rightWord^[n] w

@[simp] theorem frame_length (w : Word) : (frame w).length = 2*w.length+1 := by
  rw [frame,List.length_append,header_length]
  omega

@[simp] theorem frame_left (w v : Word) : leftWord (frame w ++ v) = w := by
  rw [frame,List.append_assoc]
  exact left_join _ _

@[simp] theorem frame_right (w v : Word) : rightWord (frame w ++ v) = v := by
  rw [frame,List.append_assoc]
  exact right_join _ _

lemma enumerate_succ (n : ℕ) (f : ℕ → Word) :
    enumerate (n+1) f = enumerate n f ++ f n := by simp [enumerate,List.range_succ]

lemma fields_succ (n : ℕ) (f : ℕ → Word) :
    fields (n+1) f = fields n f ++ frame (f n) := enumerate_succ _ _

lemma skipFields_add (n k : ℕ) (u : Word) :
    skipFields (n+k) u = skipFields k (skipFields n u) := by
  rw [Nat.add_comm,skipFields,Function.iterate_add_apply]
  rfl

theorem skip_fields (n : ℕ) (f : ℕ → Word) (v : Word) :
    skipFields n (fields n f ++ v) = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [fields_succ,List.append_assoc,skipFields_add,ih]
    exact frame_right _ _

theorem read_fields {i n : ℕ} (lt : i < n) (f : ℕ → Word) (v : Word) :
    leftWord (skipFields i (fields n f ++ v)) = f i := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rw [fields_succ,List.append_assoc]
    by_cases e : i = n
    · rw [e,skip_fields,frame_left]
    exact ih (by omega) _

theorem leftWord_length_le (w : Word) : (leftWord w).length ≤ w.length := by
  simp only [leftWord,List.length_take,List.length_drop]
  omega

theorem rightWord_length_le (w : Word) : (rightWord w).length ≤ w.length := by
  simp only [rightWord,List.length_drop]
  omega

theorem skipFields_length_le (n : ℕ) (w : Word) : (skipFields n w).length ≤ w.length := by
  induction n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [skipFields_add]
    exact (rightWord_length_le _).trans ih

variable {f : Args m → Word} {k : Args m → ℕ}

theorem Computes.frame (hf : Computes f) : Computes (fun x => Poly.frame (f x)) :=
  (hf.unaryLength.append (const [false])).append hf

theorem Computes.skipFields (hf : Computes f) (hk : ComputesNat k) :
    Computes (fun x => Poly.skipFields (k x) (f x)) := by
  have h : Computes (fun x => Poly.unary (k x)) := hk
  obtain ⟨p,hp⟩ := hf.length
  have iter := hf.iterate h (proj 0).rightWord p
  simp only [unary_length,Fin.cons_zero] at iter
  exact iter (fun x i _ => (skipFields_length_le i (f x)).trans (hp x))

end Rigidity.E3.Poly
