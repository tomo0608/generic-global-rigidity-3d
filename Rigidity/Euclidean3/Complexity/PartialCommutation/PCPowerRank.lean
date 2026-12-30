import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPowerTest

noncomputable section
open Finset Matrix
open scoped Classical Kronecker
namespace Rigidity.E3.PC

variable {ι κ α : Type} [Fintype ι] [Fintype α] {J : Finset (Fin 3)} (p : PowerTest)

private theorem query_spec {l m n : ℕ} (T : System (Fin l ⊕ Fin m) (Fin l ⊕ Fin n) α)
    (qs : List T.PowerQuery) (mem : ∀ q, q ∈ qs) (ok : p.Solves J)
    (h : T.Supported J) (found : ∃ x : Input α, T.detects x.data) :
    T.detects (firstGood qs (p.ask T) T.queryHit (zeroPoint α)).data := by
  obtain ⟨x,hx⟩ := found
  obtain ⟨q,hq⟩ := (T.detects_iff_queryHit x).mp hx
  have good : T.queryHit q (p.ask T q) :=
    ok T.square (q.1.val+1) (.inl q.2.1) (.inr (.inr q.2.2)) (T.square_supported h) ⟨x,hq⟩
  exact (T.detects_iff_queryHit _).mpr
    (firstGood_spec qs (p.ask T) T.queryHit (zeroPoint α) q (mem q) good)

attribute [local irreducible] System.powerQueries firstGood
theorem PowerTest.toTester_solves (ok : p.Solves J) : Tester.Solves p.toTester J :=
  fun {_} [_] {_ _ _} T => query_spec p T T.powerQueries T.mem_powerQueries ok

theorem PowerTest.runRank_spec [Fintype κ] (p : PowerTest) (ok : p.Solves J)
    (S : System ι κ α) (supp : S.Supported J) :
    (S.runRank p.toTester).1 = S.pcRank ∧
    Good S S.pcRank (S.runRank p.toTester).2 ∧
    Small (Fintype.card ι + Fintype.card κ) (S.runRank p.toTester).2 ∧
    (S.eval (S.runRank p.toTester).2.data).rank =
      S.pcRank * Block.volume (S.runRank p.toTester).2.sizes :=
  S.runRank_spec p.toTester supp (p.toTester_solves ok)

end Rigidity.E3.PC
