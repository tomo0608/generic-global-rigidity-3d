import Rigidity.Euclidean3.Complexity.Programs.PolyStateCode

/-! Branches are pointwise on the fields, including for entries indexed
outside the active rectangle. Thus no common dimensions are required. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

variable {F G : Args m → State} {w : Args m → Word} {a b : Args m → ℕ}

theorem Computes.ifEmptyState (hw : Computes w) (hF : ComputesState F) (hG : ComputesState G) :
    ComputesState (fun x => if w x = [] then F x else G x) := by
  refine ⟨?_,fun k => ?_,fun k => ?_⟩
  · apply (hw.ifEmpty hF.level.bits hG.level.bits).congr
    intro x
    by_cases h : w x = [] <;> simp [h]
  · apply (hw.ifEmpty (hF.dims k).bits (hG.dims k).bits).congr
    intro x
    by_cases h : w x = [] <;> simp [h]
  have f := hF.data k
  have g := hG.data k
  unfold ComputesTables ComputesTable at f g ⊢
  apply (hw.weaken.weaken.weaken.ifEmpty f.bits g.bits).congr
  intro x
  by_cases h : w (Fin.tail (Fin.tail (Fin.tail x))) = [] <;> simp [h]

theorem ComputesNat.iteState (ha : ComputesNat a) (hb : ComputesNat b)
    (hF : ComputesState F) (hG : ComputesState G) :
    ComputesState (fun x => if a x = b x then F x else G x) := by
  have test := ha.ifEq hb (Poly.const []) (Poly.const [true])
  apply (test.ifEmptyState hF hG).congr
  intro x
  by_cases h : a x = b x <;> simp [h]

theorem ComputesNat.ltState (ha : ComputesNat a) (hb : ComputesNat b)
    (hF : ComputesState F) (hG : ComputesState G) :
    ComputesState (fun x => if a x < b x then F x else G x) := by
  have test := ha.ifLt hb (Poly.const []) (Poly.const [true])
  apply (test.ifEmptyState hF hG).congr
  intro x
  by_cases h : a x < b x <;> simp [h]

theorem ComputesNat.leState (ha : ComputesNat a) (hb : ComputesNat b)
    (hF : ComputesState F) (hG : ComputesState G) :
    ComputesState (fun x => if a x ≤ b x then F x else G x) := by
  apply (hb.ltState ha hG hF).congr
  intro x
  split <;> split <;> first | rfl | omega

end Rigidity.E3.Poly
