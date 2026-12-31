module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicShrink

@[expose] public section

/-! Cyclic flats of Euclidean three-dimensional rigidity are unions of
five-cliques. We induct directly on the flat via circuits, using the
five-neighbour analysis of Jackson–Tanigawa (arXiv:2612.32313, §4).
Together with the flat formula this yields the sequence criterion. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
namespace Cyclic
open Flat
variable {n : ℕ} {V X : Finset (Fin n)} {F : Pairs n} {e : Fin n × Fin n}

lemma witness (xs : X ⊆ V) (size : 5 ≤ X.card)
    (xp : pairs X ⊆ F) (he : e ∈ pairs X) :
    ∃ Y ⊆ V, Y.card = 5 ∧ pairs Y ⊆ F ∧ e ∈ pairs Y := by
  obtain ⟨m,l⟩ := mem_filter.mp he
  obtain ⟨a,b⟩ := mem_product.mp m
  obtain ⟨Y,sub,ys,sz⟩ := exists_subsuperset_card_eq
    (insert_subset a (singleton_subset_iff.mpr b))
    (card_le_two.trans (by decide : 2 ≤ 5)) size
  exact ⟨Y,Subset.trans ys xs,sz,Subset.trans (pairs_mono ys) xp,
    mem_filter.mpr ⟨mem_product.mpr ⟨sub (by simp),sub (by simp)⟩,l⟩⟩

theorem edge (jt : Source.jt44) (fs : F ⊆ pairs V)
    (flat : RankClosure V (euclideanRank V) F = F) (he : e ∈ F)
    (nc : euclideanRank V (F.erase e) = euclideanRank V F) :
    ∃ X ⊆ V, X.card = 5 ∧ pairs X ⊆ F ∧ e ∈ pairs X := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    obtain ⟨C,sub,ec,cyc,v,hv,big,small,_⟩ := pick_circuit fs he nc
    let G := graphOf C
    have eq : edges G V = C := graph_edges (Subset.trans sub fs)
    have red : Redundant G V := by unfold Redundant; rwa [eq]
    have inc : edges G V ⊆ F := by rwa [eq]
    let N := nbr G V v
    let X := insert v N
    have xs : X ⊆ V := insert_subset hv (filter_subset _ _)
    have size : 5 ≤ X.card := by
      have no : v ∉ N := fun h => (mem_filter.mp h).2.ne rfl
      rw [show X = _ from rfl,card_insert_of_notMem no]
      exact Nat.succ_le_succ big
    have xp := completed jt fs flat inc red hv big small
    by_cases hit : e ∈ pairs X
    · exact witness xs size xp hit
    obtain ⟨lt,m,h⟩ := shrink fs inc red (show e ∈ edges G V by rwa [eq]) hv big xp hit
    obtain ⟨Y,ys,sz,yp,k⟩ := ih _ lt (Subset.trans lt.1 fs)
      (vertex_flat fs flat hv (size.trans (card_le_card xs))) m h
    exact ⟨Y,ys,sz,Subset.trans yp lt.1,k⟩

end Cyclic

theorem cyclic_cliques (jt : Source.jt44) : CyclicCliques := by
  intro n G V flat cyc i hi j hj adj
  have m := pair_edge hi hj adj
  obtain ⟨X,xs,xn,p,h⟩ := Cyclic.edge jt (filter_subset _ _) flat m (cyc _ m)
  refine ⟨X,xs,xn,(Flat.cliques xs).mp p,?_⟩
  have k := mem_product.mp (mem_filter.mp h).1
  rcases le_total i j with l|l
  · simpa [pairOf,min_eq_left l,max_eq_right l] using k
  simpa [pairOf,min_eq_right l,max_eq_left l] using k.symm

theorem jt12_of_jt44 (jt : Source.jt44) : Source.jt12 :=
  jt12_iff_cyclic.mpr (cyclic_cliques jt)

end Rigidity.E3
