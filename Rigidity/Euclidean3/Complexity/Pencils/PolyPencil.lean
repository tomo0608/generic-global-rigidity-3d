import Rigidity.Euclidean3.Complexity.Pencils.PolyPencilConvert

/-! Correctness of the graph-to-pencil bit transformation, including
graphs of order zero. -/
open Finset
namespace Rigidity.E3.Poly
variable {m n : ℕ}

def ixTag : E3.Block.Ix n → Bool := Sum.elim (fun _ => false) (fun _ => true)

def ixA : E3.Block.Ix n → ℕ := Sum.elim (fun e => e.1.val) (fun e => e.1.val)

def ixB : E3.Block.Ix n → ℕ := Sum.elim (fun e => e.2.val) (fun e => e.2.val)

lemma enumerate_order (n : ℕ) (p : ℕ → Word) :
    enumerate n p = (List.finRange n).flatMap (fun i => p i.val) := by
  rw [enumerate,← List.map_coe_finRange,List.flatMap_map]

lemma enumIx_order (n : ℕ) (p : Bool → ℕ → ℕ → Word) :
    enumIx n p = (ixOrder n).flatMap (fun a => p (ixTag a) (ixA a) (ixB a)) := by
  simp only [enumIx,enumerate_order,ixOrder,pairOrder,List.flatMap_append,List.flatMap_map,
    List.flatMap_assoc]
  rfl

theorem coeffBits_correct (G : Graph n) (a b : E3.Block.Ix n) (k : Fin 3) (i : Fin n) :
    coeffBits (encodeGraph G) n (ixTag a) (ixA a) (ixB a) (ixTag b) (ixA b) (ixB b) k i =
    encodeCoeff (E3.Block.pencil (edges G univ) a b k i) := by
  rcases a with ⟨u,v⟩|x <;> rcases b with y|⟨j,l⟩ <;> first | rfl | exact coeffBits_graph G u v j l k i

theorem convert_graph (G : Graph n) :
    convert (encodeGraph G) = encodePencil (E3.Block.pencil (edges G univ)) := by
  rw [convert,encodeGraph_dimension,encodePencil]
  simp only [convertBody,enumIx_order,enumerate_order,coeffBits_correct]

theorem convert_graph_length (G : Graph n) :
    (convert (encodeGraph G)).length = n+1 + (n*n+3*n)*(n*n+3*n)*3*n*2 := by
  rw [convert_graph,encodePencil_length]

/-- Injectivity even when the two input dimensions are initially unknown. -/
theorem encodePencil_injOn :
    Set.InjOn (fun p : Σ n, E3.Block.Pencil n => encodePencil p.2)
      {p | Ternary p.2} := by
  rintro ⟨n,B⟩ hb ⟨m,D⟩ hd eq
  have dim : n = m := encodePencil_size_eq eq
  subst m
  have same : B = D := encodePencil_injective hb hd eq
  rw [same]

end Rigidity.E3.Poly
