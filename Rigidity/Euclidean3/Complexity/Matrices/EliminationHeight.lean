import Rigidity.Euclidean3.Complexity.Matrices.Elimination
import Rigidity.Euclidean3.Complexity.Matrices.PolyMinor

/-! Uniform polynomial bounds for the bit heights of all intermediate
entries reached by exact elimination with arbitrary nonzero pivots. -/

open Rigidity.E3.Poly
namespace Rigidity.E3.PC.Elimination.Invariant
variable {ι κ : Type} {k n h : ℕ} {A B : Matrix ι κ ℚ}

theorem height_step (inv : Invariant A B k) (bound : ∀ i j, ratHeight (A i j) ≤ h)
    (a : ι) (b : κ) :
    ratHeight (B a b) ≤ minorBound (k+1) h + minorBound k h := by
  obtain ⟨s,t,r,c,_,e⟩ := inv.entry a b
  rw [e]
  exact ratHeight_minor_div A bound s t r c

variable [Fintype ι] [Fintype κ]

theorem height_le (inv : Invariant A B k) (bound : ∀ i j, ratHeight (A i j) ≤ h)
    (size : A.rank ≤ n) (a : ι) (b : κ) :
    ratHeight (B a b) ≤ 2 * minorBound n h := by
  by_cases nz : B a b = 0
  · rw [nz, show ratHeight 0 = 1 by simp [ratHeight], minorBound]
    omega
  obtain ⟨s,t,r,c,_,e⟩ := inv.entry a b
  have nonzero : (A.submatrix s t).det ≠ 0 := by
    intro eq
    exact nz (by rw [e,eq,zero_div])
  rw [e]
  exact ratHeight_minor_div_le A bound s t r c ((minor_le_rank A nonzero).trans size)
    (inv.le_rank.trans size)

theorem height (inv : Invariant A B k) (bound : ∀ i j, ratHeight (A i j) ≤ h)
    (a : ι) (b : κ) :
    ratHeight (B a b) ≤ 2 * minorBound (A.rank + 1) h :=
  inv.height_le bound (Nat.le_succ _) a b

end Rigidity.E3.PC.Elimination.Invariant
