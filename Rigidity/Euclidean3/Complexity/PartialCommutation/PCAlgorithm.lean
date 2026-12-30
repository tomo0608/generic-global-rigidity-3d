import Rigidity.Euclidean3.Complexity.PartialCommutation.PCFrontier
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPowerRank
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordRecover
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCEntryPencil
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable [DecidableEq ι] (S : System ι ι α) (k : Fin 3) (t : ℕ) (a b : ι)
  (p : PowerTest) {J : Finset (Fin 3)}

/-- One simultaneous substitution is used only for correctness. The
algorithm itself retains a small subset after each extension. -/
theorem System.accurate_hit (ok : p.Solves (J.erase k)) (supp : S.Supported J)
    (hit : ∃ x : Input α, S.PowerHit t a b x) :
    ∃ x : Input α, 0 < Block.volume x.sizes ∧ S.PowerHit t a b x ∧
      S.Accurate k x.data t a (S.wordScore k t a p.toTester) := by
  let H := (shortWords α t).powerset
  have gain : Fintype.card (Fin (t+1) × ι) < (S.entryPencil t a b).pcRank := by
    obtain ⟨x,nz⟩ := hit
    exact (System.lt_pcRank _).mpr ⟨_,x.data,(S.entryPencil_gt t a b x.data).mpr nz⟩
  obtain ⟨x,pos,nz,eq⟩ := pcRank_common_extra
    (I := fun W : H => Nodes ι t W.val ⊕ W.val)
    (J := fun W : H => Nodes ι t W.val ⊕ (Fin (t+1) × ι))
    (fun W => S.historyPencil k t a W.val) _ gain
  refine ⟨x,volume_pos pos,(S.entryPencil_gt t a b x.data).mp nz,?_⟩
  intro W hW
  exact S.score_exact k t a W p.toTester (p.toTester_solves ok) supp x.data (eq ⟨W,mem_powerset.mpr hW⟩)

def PowerTest.liftClass (p : PowerTest) (k : Fin 3) : PowerTest :=
  fun {_ _} [_] [_] [_] S t a b =>
    p.findWord S k t a b (frontier (S.wordScore k t a p.toTester) t)

theorem PowerTest.liftClass_solves (p : PowerTest) (k : Fin 3) (ok : p.Solves (J.erase k)) :
    PowerTest.Solves (p.liftClass k) J := by
  intro ι α _ _ _ S t a b supp hit
  obtain ⟨x,_,⟨u,v,nz⟩,acc⟩ := S.accurate_hit k t a b p ok supp hit
  obtain ⟨w,hw,y,z,h⟩ := S.frontier_hit k x.data t a _ acc nz
  exact p.findWord_hit S k t a b _ ok supp (x := x) hw h

def threeTests : PowerTest := PowerTest.liftClass (PowerTest.liftClass (PowerTest.liftClass PowerTest.empty 2) 1) 0

theorem threeTests_solves : threeTests.Solves univ := by
  apply PowerTest.liftClass_solves
  apply PowerTest.liftClass_solves
  apply PowerTest.liftClass_solves
  rw [show (((univ : Finset (Fin 3)).erase 0).erase 1).erase 2 = ∅ by decide]
  exact PowerTest.empty_solves

def System.algorithm (A : System ι κ α) : State α := A.runRank threeTests.toTester

omit [DecidableEq ι] in
theorem System.algorithm_spec (A : System ι κ α) :
    A.algorithm.1 = A.pcRank ∧
    Good A A.pcRank A.algorithm.2 ∧
    Small (Fintype.card ι + Fintype.card κ) A.algorithm.2 ∧
    (A.eval A.algorithm.2.data).rank = A.pcRank * Block.volume A.algorithm.2.sizes :=
  threeTests.runRank_spec threeTests_solves A (by intro j h; exact (h (mem_univ _)).elim)

theorem graph_algorithm (G : Graph n) :
    (graphSystem G).algorithm.1 = rank G univ :=
  (graphSystem G).algorithm_spec.1.trans (graph_rank G)

end Rigidity.E3.PC
