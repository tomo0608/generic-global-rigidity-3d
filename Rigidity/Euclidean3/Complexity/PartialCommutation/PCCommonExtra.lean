import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCommon
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable {μ β : Type} [Finite β] {I J : β → Type}
    [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]

/-- Simultaneous maximization while preserving a strict rank test on
one additional system. -/
theorem pcRank_common_extra (S : ∀ i, System (I i) (J i) α) (A : System ι κ α)
    (h : r < A.pcRank) :
    ∃ x : Input α, (∀ k, 0 < x.sizes k) ∧
      r * Block.volume x.sizes < (A.eval x.data).rank ∧
      ∀ i, ((S i).eval x.data).rank = (S i).pcRank * Block.volume x.sizes := by
  letI := Fintype.ofFinite β
  let P : Option β → Type := fun o => Option.elim o ι I
  let Q : Option β → Type := fun o => Option.elim o κ J
  letI : ∀ o, Fintype (P o) := fun o => by
    cases o with
    | none => exact inferInstanceAs (Fintype ι)
    | some i => exact inferInstanceAs (Fintype (I i))
  letI : ∀ o, Fintype (Q o) := fun o => by
    cases o with
    | none => exact inferInstanceAs (Fintype κ)
    | some i => exact inferInstanceAs (Fintype (J i))
  let B : ∀ o, System (P o) (Q o) α := fun o => by
    cases o with
    | none => exact A
    | some i => exact S i
  obtain ⟨x,pos,eq⟩ := pcRank_common B
  have top : (A.eval x.data).rank = A.pcRank * Block.volume x.sizes := eq none
  exact ⟨x,pos,((Nat.mul_lt_mul_right (volume_pos pos)).mpr h).trans_eq top.symm,
    fun i => eq (some i)⟩

end Rigidity.E3.PC
