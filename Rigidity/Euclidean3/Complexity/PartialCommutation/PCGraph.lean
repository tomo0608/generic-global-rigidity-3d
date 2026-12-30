import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSystem
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

/-- Least integral upper bound for normalized finite tensor ranks. -/
def System.Bounded (S : System ι κ α) (r : ℕ) : Prop :=
  ∀ d, ∀ M : Point α d, (S.eval M).rank ≤ r * Block.volume d

lemma System.bounded_width (S : System ι κ α) : S.Bounded (Fintype.card κ) := by
  intro d M
  simpa [Block.volume] using (S.eval M).rank_le_card_width

def System.pcRank (S : System ι κ α) : ℕ :=
  Nat.find (show ∃ r, S.Bounded r from ⟨_,S.bounded_width⟩)

theorem System.pcRank_le (S : System ι κ α) : S.pcRank ≤ r ↔ S.Bounded r := by
  constructor
  · intro h d M
    have b : S.Bounded S.pcRank := Nat.find_spec (show ∃ r, S.Bounded r from ⟨_,S.bounded_width⟩)
    exact (b d M).trans (Nat.mul_le_mul_right _ h)
  exact fun h => Nat.find_min' _ h

theorem System.lt_pcRank (S : System ι κ α) :
    r < S.pcRank ↔ ∃ d, ∃ M : Point α d, r * Block.volume d < (S.eval M).rank := by
  rw [← not_le,S.pcRank_le,System.Bounded]
  push_neg
  rfl

def ofPencil (B : Block.Pencil n) : System (Block.Ix n) (Block.Ix n) (Fin n) where
  base := 0
  coeff k i := Matrix.of fun a b => (B a b k i : ℚ)

lemma ofPencil_eval (B : Block.Pencil n) (M : Point (Fin n) d) :
    ((ofPencil B).eval M).rank = Block.tensorRank B (fun i k => M k i) := by
  let e := (Equiv.refl (Block.Ix n)).prodCongr (Fintype.equivFin (Block.TensorIndex d))
  have h : (ofPencil B).eval M =
      (Block.expand B (Block.liftTensor (d := d) (fun i k => M k i))).submatrix e e := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [System.eval,ofPencil,Block.expand,Block.liftTensor,e,Matrix.reindex_apply]
  rw [h,Matrix.rank_submatrix]
  rfl

def graphSystem (G : Graph n) := ofPencil (Block.pencil (edges G univ))

theorem graph_rank (G : Graph n) : (graphSystem G).pcRank = rank G univ := by
  apply le_antisymm
  · rw [System.pcRank_le]
    intro d M
    rw [graphSystem,ofPencil_eval,mul_comm]
    exact Block.tensor_upper G _
  have b := ((graphSystem G).pcRank_le (r := (graphSystem G).pcRank)).mp le_rfl
  obtain ⟨p,_,hp⟩ := Block.tensor_witness G
  let d : Fin 3 → ℕ := fun _ => 1
  have h := b d (fun k i => Block.pointTensor d p i k)
  rw [graphSystem,ofPencil_eval,hp d,Block.volume_eq] at h
  simpa [d] using h

end Rigidity.E3.PC
