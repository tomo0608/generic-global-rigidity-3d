import Rigidity.Euclidean3.Complexity.Pencils.PolyPowerTrial
import Rigidity.Euclidean3.Complexity.Tensors.PolySquare
import Rigidity.Euclidean3.Complexity.Pencils.PolyPencilSystem
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


variable {p : PowerRoutine} {J : Finset (Fin 3)}
  {a : ℕ} {B : Table} {A : Triple}

lemma query_bound (r c a : ℕ) (B : Table) (A : Triple)
    (z : (normalizedSystem r c a B A).PowerQuery) :
    z.2.1.val ≤ r+c ∧ z.2.2.val ≤ r+c ∧ z.1.val ≤ trialLimit r c := by
  have b₁ := z.2.1.isLt
  have b₂ := z.2.2.isLt
  have row := (Fintype.card_congr (normalRows r c B)).trans (Fintype.card_fin _)
  have col := (Fintype.card_congr (normalCols r c B)).trans (Fintype.card_fin _)
  have tr := (toMatrix r c B).rank_le_card_height.trans_eq (Fintype.card_fin r)
  have bound : (normalizedSystem r c a B A).cutoff =
      (toMatrix r c B).rank * PC.gapBound (r+c)^3 :=
    congrArg₂ Nat.mul (Fintype.card_fin _) (congrArg (fun s => PC.gapBound s ^ 3)
      (congrArg₂ Nat.add row col))
  refine ⟨?_,?_,(Nat.le_of_lt_succ z.1.isLt).trans (bound.le.trans (Nat.mul_le_mul_right _ tr))⟩
  · exact b₁.le.trans ((Nat.sub_le _ _).trans ((Fintype.card_fin r).le.trans (Nat.le_add_right _ _)))
  exact b₂.le.trans ((Nat.sub_le _ _).trans ((Fintype.card_fin c).le.trans (Nat.le_add_left _ _)))

theorem PowerRoutine.Solves.above (hp : p.Solves J) : p.probe.Above J := by
  intro r c a B A supp high
  let T := normalizedSystem r c a B A
  have gain : Fintype.card (Fin (toMatrix r c B).rank) < T.pcRank :=
    (Fintype.card_fin _).trans_lt (high.trans_eq (normalizedSystem_pcRank ..).symm)
  obtain ⟨y,det⟩ := (T.normal_gain_iff (normalizedSystem_base ..)).mp gain
  obtain ⟨z,hz⟩ := (T.detects_iff_queryHit y).mp det
  let w : Bool → ℕ := fun b => if b then z.2.1.val else z.2.2.val
  have hs := square_supported r c a B A (normalizedSystem_supported _ _ _ _ _ supp)
  have e := hp _ _ _ _ _ _ _ hs (queryHit_possible r c a B A z ⟨y,hz⟩)
  let x := p.ask r c a B A w z.1.val
  have hit := (queryHit_iff_tableHit r c a B A z x).mpr e
  have detects := (T.detects_iff_queryHit ⟨x.dims,tablePoint a x.dims x.data⟩).mpr ⟨z,hit⟩
  have won : p.score r c a B A w z.1.val = 1 := scaleTrial_wins detects
  obtain ⟨hi,hj,hk⟩ := query_bound r c a B A z
  have best := PC.search3_max (p.score r c a B A) (r+c) (trialLimit r c) w z.1.val
    (by intro b; cases b; exact hj; exact hi) hk
  rw [won] at best
  change 1 ≤ wins r c a B A (p.probe r c a B A) at best
  exact wins_iff.mp (le_antisymm (by unfold wins; split <;> decide) best)

theorem PowerRoutine.tableRank (time : p.Runs) (ok : p.Solves Finset.univ) : TableRankTime := by
  intro m r c a B A hr hc ha hb hA
  apply (Probe.Runs.solve (p := p.probe) (PowerRoutine.Runs.probe time) hr hc ha hb hA).level.bits.congr
  intro x
  exact congrArg unary (Probe.Above.correct (p := p.probe) (PowerRoutine.Solves.above ok) (fun k hk => False.elim (hk (Finset.mem_univ k))))

theorem dbt32_of_power (time : p.Runs) (ok : p.Solves Finset.univ) : Source.dbt32 :=
  dbt32_of_tableRank (PowerRoutine.tableRank time ok)

end Rigidity.E3.Poly
