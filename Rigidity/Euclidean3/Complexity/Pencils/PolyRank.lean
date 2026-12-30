import Rigidity.Euclidean3.Complexity.Matrices.PolyElimTrace
import Rigidity.Euclidean3.Complexity.Matrices.EliminationHeight
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open PC.Elimination

/-- A malformed input is first read as a bounded rectangular table. -/
theorem elim_bound (w : Word) (n : ℕ) (hn : n ≤ w.length) :
    (elimStep^[n] (startRank w)).length ≤ elimBound.eval w.length := by
  let A := decodeFinMatrix (rows w) (cols w) w
  obtain ⟨k,B,e,p,le,_,_⟩ := elimTrace A (Invariant A) (Invariant.start A)
    (fun _ _ inv => inv.step) n
  rw [startRank_eq,e]
  apply tally_bound _ (le.trans hn) (rows_le w) (cols_le w)
  have h : ∀ i j, ratHeight (A i j) ≤ w.length + 1 := fun i j =>
    (entry_height_le w i.val j.val).trans (by omega)
  have s := A.rank_le_card_width
  rw [Fintype.card_fin] at s
  exact p.height_le h ((s.trans (cols_le _)).trans (Nat.le_succ _))

theorem elim_computes : Computes (fun x : Args 1 => elimRank (x 0)) :=
  elim_computes_of_bound elim_bound

theorem Computes.elimRank (h : Computes u) : Computes (fun x => Poly.elimRank (u x)) :=
  elim_computes.comp (g := fun _ => u) (fun _ => h)

theorem elim_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding elimRank) :=
  elim_computes.unary

/-- Exact rank over the rationals in uniform deterministic bit time. -/
theorem rational_rank :
    ∃ f : Word → Word,
      Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding f) ∧
      ∀ {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ), f (encodeFinMatrix A) = unary A.rank :=
  ⟨elimRank,elim_polytime,fun A => elimRank_correct A⟩

end Rigidity.E3.Poly
