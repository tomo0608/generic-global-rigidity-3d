module

public import Rigidity.Euclidean3.Geometry.DualSum
public import Rigidity.Euclidean3.LocalRigidity.Rigidity
public import Rigidity.Euclidean3.LocalRigidity.Maximality

@[expose] public section

/-! Dual rank on the edges. Edges outside the ground set count freely. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {v : Fin n} {E F D : Pairs n}

def dual (V : Finset (Fin n)) (E F : Pairs n) : ℤ :=
  F.card + (euclideanRank V (E \ F) : ℤ) - euclideanRank V E

def starAt (E : Pairs n) (v : Fin n) := E.filter fun e => e.1 = v ∨ e.2 = v

lemma star_complement (G : Graph n) (V : Finset (Fin n)) (v : Fin n) :
    edges G V \ starAt (edges G V) v = edges G (V.erase v) := by
  ext ⟨i,j⟩
  simp only [starAt,edges,pairs,mem_sdiff,mem_filter,mem_product,mem_erase]
  tauto

lemma rank_inside (ws : W ⊆ V) (G : Graph n) :
    euclideanRank V (edges G W) = rank G W := by
  unfold euclideanRank rank
  rw [graphOf_edges]
  have a : restrict (restrict G W) V = restrict G W := by
    ext i j
    exact ⟨fun h => h.2.2,fun h => ⟨ws h.1,ws h.2.1,h⟩⟩
  rw [a]

lemma rank_drop (G : Graph n) (V : Finset (Fin n)) (e : Fin n × Fin n)
    (he : e ∈ edges G V) :
    euclideanRank V (edges G V \ {e}) = rank (dropEdge G e.1 e.2) V := by
  rw [← euclideanRank_edges]
  congr 1
  ext ⟨i,j⟩
  have lt := (mem_filter.mp (mem_filter.mp he).1).2
  simp only [edges,mem_sdiff,mem_filter,mem_singleton,dropEdge,SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff,Sym2.eq_iff]
  constructor
  · rintro ⟨⟨p,h⟩,k⟩
    refine ⟨p,h,?_⟩
    rintro (⟨a,b⟩|⟨a,b⟩)
    · exact k (Prod.ext a b)
    have m : i < j := (mem_filter.mp p).2
    rw [a,b] at m
    exact lt.asymm m
  rintro ⟨p,h,k⟩
  exact ⟨⟨p,h⟩,fun e => k (.inl ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)⟩

lemma dual_mono (es : E ⊆ pairs V) (sub : F ⊆ D) : dual V E F ≤ dual V E D := by
  have le := (euclidean_matroid V).rank_step (Subset.trans (sdiff_subset (t := F)) es)
    (sdiff_subset_sdiff (Subset.refl E) sub)
  have k : (E \ F) \ (E \ D) ⊆ D \ F := by
    intro e he
    simp only [mem_sdiff] at he ⊢
    tauto
  have c := card_le_card k
  have a := card_sdiff_add_card_eq_card sub
  unfold dual
  omega

lemma dual_rank (hr : RR G V) : Ordering.RankFn (dual V (edges G V)) := by
  let E := edges G V
  have es : E ⊆ pairs V := filter_subset _ _
  refine ⟨by simp [dual],fun _ _ => dual_mono es,?_,?_⟩
  · rintro F ⟨e,he⟩
    apply lt_of_lt_of_le _ (dual_mono es (singleton_subset_iff.mpr he))
    by_cases m : e ∈ E
    · obtain ⟨p,adj⟩ := mem_filter.mp m
      obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp p).1
      rw [dual,rank_drop G V e m,euclideanRank_edges,(hr.2 _ i _ j adj).2,hr.1.2,card_singleton]
      omega
    have eq : E \ {e} = E := sdiff_eq_self_of_disjoint
      (disjoint_singleton_right.mpr m)
    simp [dual,eq]
  intro F H
  have s := rank_submod (Subset.trans (sdiff_subset (t := F)) es)
    (Subset.trans (sdiff_subset (t := H)) es)
  have i : E \ (F ∩ H) = E \ F ∪ E \ H := by ext; simp only [mem_sdiff,mem_inter,mem_union]; tauto
  have u : E \ (F ∪ H) = E \ F ∩ (E \ H) := by ext; simp only [mem_sdiff,mem_inter,mem_union]; tauto
  have c := card_union_add_card_inter F H
  change dual V E _ + dual V E _ ≤ dual V E _ + dual V E _
  unfold dual
  rw [i,u]
  omega

end Rigidity.E3
