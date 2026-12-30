import Rigidity.Euclidean3.Complexity.PartialCommutation.PCHistoryPencil
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCommonExtra
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable [DecidableEq ι] (S : System ι ι α) (k : Fin 3) (t : ℕ) (a : ι)
  (p : Tester) {J : Finset (Fin 3)}

theorem System.accurate_exists (ok : p.Solves (J.erase k)) (supp : S.Supported J) :
    ∃ x : Input α, 0 < Block.volume x.sizes ∧
      S.Accurate k x.data t a (S.wordScore k t a p) := by
  let H := (shortWords α t).powerset
  obtain ⟨x,pos,eq⟩ := pcRank_common
    (I := fun W : H => Nodes ι t W.val ⊕ W.val)
    (J := fun W : H => Nodes ι t W.val ⊕ (Fin (t+1) × ι))
    (fun W => S.historyPencil k t a W.val)
  refine ⟨x,volume_pos pos,?_⟩
  intro W hW
  exact S.score_exact k t a W p ok supp x.data (eq ⟨W,mem_powerset.mpr hW⟩)

theorem System.frontier_small (ok : p.Solves (J.erase k)) (supp : S.Supported J)
    (n : ℕ) (hn : n ≤ t) :
    (frontier (S.wordScore k t a p) n).card ≤ max 1 ((t+1) * Fintype.card ι) := by
  obtain ⟨x,pos,acc⟩ := S.accurate_exists k t a p ok supp
  exact S.frontier_bound k x.data t a _ acc pos n hn

end Rigidity.E3.PC
