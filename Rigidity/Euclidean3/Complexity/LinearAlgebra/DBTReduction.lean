import Rigidity.Euclidean3.Complexity.Pencils.PolyPencil
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCGraph

/-! Bit-level reduction of the generic rank problem in dimension three to
the normalized tensor rank of a ternary linear matrix. -/

open Finset
namespace Rigidity.E3.Poly

theorem convert_rank {n : ℕ} (G : Graph n) :
    ∃ B : E3.Block.Pencil n, Ternary B ∧ convert (encodeGraph G) = encodePencil B ∧
      (PC.ofPencil B).pcRank = rank G univ :=
  ⟨_,pencil_ternary _,convert_graph G,PC.graph_rank G⟩

/-- The remaining algorithmic input is uniform over all sizes. -/
theorem dbt32_of_pencil (f : Word → Word) (time : Computes (fun x : Args 1 => f (x 0)))
    (spec : ∀ {n : ℕ} (B : E3.Block.Pencil n), Ternary B →
      f (encodePencil B) = unary (PC.ofPencil B).pcRank) : Source.dbt32 := by
  have prog : Computes (fun x : Args 1 => f (convert (x 0))) :=
    time.comp (g := fun _ => fun x : Args 1 => convert (x 0)) (fun _ => converts)
  refine ⟨fun s => f (convert s),prog.unary,?_⟩
  intro n G
  obtain ⟨B,t,e,r⟩ := convert_rank G
  change f (convert (encodeGraph G)) = unary (rank G univ)
  rw [e,spec B t,r]

end Rigidity.E3.Poly
