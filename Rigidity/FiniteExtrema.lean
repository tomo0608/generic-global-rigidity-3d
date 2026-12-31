module
public import Mathlib.Order.Preorder.Finite

public section

namespace Rigidity

variable {α : Type*} [PartialOrder α]

theorem minimal_in (s : Set α) (h : s.Finite) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x → x = y := by
  obtain ⟨x, hx, hm⟩ := Set.Finite.exists_minimalFor id s h hs
  exact ⟨x, hx, fun _ hy le => le_antisymm (hm hy le) le⟩

theorem maximal_in (s : Set α) (h : s.Finite) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y → x = y := by
  obtain ⟨x, hx, hm⟩ := Set.Finite.exists_maximalFor id s h hs
  exact ⟨x, hx, fun _ hy le => le_antisymm le (hm hy le)⟩

end Rigidity
