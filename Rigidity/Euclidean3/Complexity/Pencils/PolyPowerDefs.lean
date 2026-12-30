import Rigidity.Euclidean3.Complexity.Tensors.PolySplitIndex
import Rigidity.Euclidean3.Complexity.Programs.PolyStateCode
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPowerTest

/-! Nonzero blocks of a matrix power, with natural row and column
arguments and a table representation of the square system. -/
namespace Rigidity.E3.Poly

def TableHit (q a : ℕ) (B : Table) (A : Triple) (j u v : ℕ) (x : State) : Prop :=
  ∃ (i k : Fin q), i.val = u ∧ k.val = v ∧
    (tableSystem q q a B A).PowerHit j i k ⟨x.dims,tablePoint a x.dims x.data⟩

def PossibleHit (q a : ℕ) (B : Table) (A : Triple) (j u v : ℕ) : Prop :=
  ∃ (i k : Fin q), i.val = u ∧ k.val = v ∧
    ∃ y : PC.Input (Fin a), (tableSystem q q a B A).PowerHit j i k y

lemma TableHit.possible {q a j u v : ℕ} {B : Table} {A : Triple} {x : State}
    (h : TableHit q a B A j u v x) : PossibleHit q a B A j u v := by
  obtain ⟨i,k,hi,hk,hit⟩ := h
  exact ⟨i,k,hi,hk,_,hit⟩

end Rigidity.E3.Poly
