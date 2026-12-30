import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrix

/-! Bounded search for a nonempty word. At each index, the accumulator
is either a previous successful index or the current search boundary. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def firstMarked (p : ℕ → Word) : ℕ → ℕ
  | 0 => 0
  | i+1 => if firstMarked p i = i then (if p i = [] then i+1 else i) else firstMarked p i

theorem firstMarked_le (p : ℕ → Word) (n : ℕ) : firstMarked p n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ i ih =>
    rw [firstMarked]
    split_ifs <;> omega

theorem firstMarked_end (p : ℕ → Word) (n : ℕ) :
    firstMarked p n = n ↔ ∀ i, i < n → p i = [] := by
  induction n with
  | zero => simp [firstMarked]
  | succ n ih =>
    have b := firstMarked_le p n
    rw [firstMarked]
    by_cases e : firstMarked p n = n
    · rw [if_pos e]
      have h := ih.mp e
      constructor
      · intro eq i hi
        by_cases it : i = n
        · subst i
          split at eq <;> first | assumption | omega
        exact h i (by omega)
      intro all
      rw [if_pos (all n (by omega))]
    rw [if_neg e]
    exact iff_of_false (by omega) (fun all => e (ih.mpr (fun i hi => all i (by omega))))

theorem firstMarked_hit (p : ℕ → Word) (n : ℕ) (lt : firstMarked p n < n) :
    p (firstMarked p n) ≠ [] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [firstMarked] at lt ⊢
    have b := firstMarked_le p n
    by_cases e : firstMarked p n = n
    · rw [if_pos e] at lt ⊢
      split at lt
      · omega
      rename_i ne
      simp [ne]
    rw [if_neg e]
    exact ih (by omega)

theorem firstMarked_lt (p : ℕ → Word) (n : ℕ)
    (h : ∃ i, i < n ∧ p i ≠ []) : firstMarked p n < n := by
  obtain ⟨i,lt,hit⟩ := h
  exact lt_of_le_of_ne (firstMarked_le _ _) (fun e => hit ((firstMarked_end _ _).mp e i lt))

theorem ComputesNat.firstMarked {n : Args m → ℕ} (hn : ComputesNat n) (p : Args m → ℕ → Word)
    (hp : Computes (fun z : Args (m+1) => p (Fin.tail z) (z 0).length)) :
    ComputesNat (fun x => Poly.firstMarked (p x) (n x)) := by
  have hw : Computes (fun x => unary (n x)) := hn
  obtain ⟨b,hb⟩ := hw.length
  let rest := fun z : Args (m+2) => Fin.tail (Fin.tail z)
  have h := hp.cons (proj (0 : Fin (m+2))) (g := rest) (fun i => proj i.succ.succ)
  have acc := proj (Fin.succ (0 : Fin (m+1)))
  have idx := proj (0 : Fin (m+2))
  have step := acc.ifEq idx (h.ifEmpty (idx.prefix true) idx) acc
  let F := fun x i => unary (Poly.firstMarked (p x) i)
  have init : Computes (fun x => F x 0) := Poly.const []
  have iter := hw.recIndex F init step b
  simp only [unary_length] at iter hb
  refine iter ?_ ?_
  · intro x i le
    rw [show (F x i).length = Poly.firstMarked (p x) i from unary_length _]
    exact (firstMarked_le _ _).trans (le.trans (hb x))
  intro x i _
  have inj (a b : ℕ) : unary a = unary b ↔ a = b :=
    ⟨fun e => by simpa using congrArg List.length e,congrArg _⟩
  simp only [Fin.cons_succ,Fin.cons_zero,Fin.tail_cons,rest,F,← show unary i = List.replicate i true from rfl,
    unary_length,inj,Poly.firstMarked]
  split_ifs <;> rfl

end Rigidity.E3.Poly
