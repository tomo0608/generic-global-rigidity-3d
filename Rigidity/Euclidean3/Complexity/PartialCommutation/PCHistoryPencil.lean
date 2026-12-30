import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordPrune
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordWalk
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCLayers
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable [DecidableEq ι] (S : System ι ι α) (k : Fin 3) (t : ℕ) (a : ι)
    (W : Finset (List α)) {J : Finset (Fin 3)}

abbrev lettersOf (W : Finset (List α)) : W → List α := Subtype.val

abbrev Nodes (ι : Type) (t : ℕ) (W : Finset (List α)) :=
  Fin (t+1) × WalkIx ι (lettersOf W)

def System.historyPencil :
    System (Nodes ι t W ⊕ W) (Nodes ι t W ⊕ (Fin (t+1) × ι)) α :=
  (S.walks k (lettersOf W)).layers t (walkStart (lettersOf W) a) (walkExit (lettersOf W))

omit [Fintype ι] in
theorem System.history_supported (h : S.Supported J) :
    (S.historyPencil k t a W).Supported (J.erase k) :=
  System.layers_supported _ _ _ _ (S.walks_supported k _ h)

omit [DecidableEq ι] in
lemma nodes_card (h : W ⊆ shortWords α t) :
    Fintype.card (Nodes ι t W) ≤ (t+1) * (W.card * (Fintype.card ι * (t+1))) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _w : W, Fintype.card ι * (t+1) := by
      apply sum_le_sum
      intro w _
      rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((mem_shortWords _ _).mp (h w.property)))
    _ = _ := by simp


theorem System.history_rank (M : Point α d) :
    ((S.historyPencil k t a W).eval M).rank =
      Fintype.card (Nodes ι t W) * Block.volume d +
        Module.finrank ℚ (S.wordSpace k M t a W) := by
  rw [historyPencil,System.layers_rank,wordSpace,← rank_eq_finrank_span_row]
  congr 2
  ext ⟨w,u⟩ ⟨⟨j,b⟩,v⟩
  exact S.walks_pow k (lettersOf W) M j.val a b w u v


def System.wordScore (p : Tester) (W : Finset (List α)) : ℕ :=
  ((S.historyPencil k t a W).runRank p).1 - Fintype.card (Nodes ι t W)

theorem System.score_exact (p : Tester) (ok : p.Solves (J.erase k)) (supp : S.Supported J)
    (M : Point α d) (h : ((S.historyPencil k t a W).eval M).rank =
      (S.historyPencil k t a W).pcRank * Block.volume d) :
    Module.finrank ℚ (S.wordSpace k M t a W) =
      S.wordScore k t a p W * Block.volume d := by
  rw [wordScore,(System.runRank_spec _ p (S.history_supported k t a W supp) ok).1,Nat.sub_mul,← h,
    S.history_rank,Nat.add_sub_cancel_left]

end Rigidity.E3.PC
