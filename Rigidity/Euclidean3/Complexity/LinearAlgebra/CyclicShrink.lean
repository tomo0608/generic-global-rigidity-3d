module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicDelete

@[expose] public section

/-! Within a flat, complete the neighbours of a low degree circuit
vertex. Edges of the resulting clique have an immediate witness.
All other circuit edges stay redundant after deleting the vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Cyclic
open Flat
variable {n : ℕ} {G : Graph n} {V X : Finset (Fin n)} {v : Fin n}
  {C F D : Pairs n} {e : Fin n × Fin n}

lemma completed (jt : Source.jt44) (fs : F ⊆ pairs V)
    (flat : RankClosure V (euclideanRank V) F = F) (sub : edges G V ⊆ F)
    (red : Redundant G V) (hv : v ∈ V) (big : 4 ≤ (nbr G V v).card)
    (small : (nbr G V v).card ≤ 5) :
    pairs (insert v (nbr G V v)) ⊆ F := by
  rintro ⟨i,j⟩ m
  obtain ⟨ij,l⟩ := mem_filter.mp m
  obtain ⟨a,b⟩ := mem_product.mp ij
  change i < j at l
  have ord : pairOf i j = (i,j) := by simp [pairOf,min_eq_left l.le,max_eq_right l.le]
  rw [← ord]
  rcases mem_insert.mp a with rfl|hi
  · obtain ⟨jv,adj⟩ := mem_filter.mp ((mem_insert.mp b).resolve_left l.ne.symm)
    exact sub (pair_edge hv jv adj)
  rcases mem_insert.mp b with rfl|hj
  · obtain ⟨iv,adj⟩ := mem_filter.mp hi
    exact sub (pair_edge iv hv adj.symm)
  exact inside_flat fs flat sub ((pair_closed (mem_filter.mp hi).1 (mem_filter.mp hj).1 l.ne).mpr
    (closed_neighbours jt red hv big small hi hj l.ne))

lemma shrink (fs : F ⊆ pairs V) (sub : edges G V ⊆ F) (red : Redundant G V)
    (he : e ∈ edges G V) (hv : v ∈ V) (big : 4 ≤ (nbr G V v).card)
    (xp : pairs (insert v (nbr G V v)) ⊆ F) (out : e ∉ pairs (insert v (nbr G V v))) :
    let D := F ∩ pairs (V.erase v)
    D ⊂ F ∧ e ∈ D ∧ euclideanRank V (D.erase e) = euclideanRank V D := by
  intro D
  let N := nbr G V v
  let X := insert v N
  have ns : N ⊆ V.erase v := nbr_subset
  have ds : D ⊆ pairs (V.erase v) := inter_subset_right
  have df : D ⊆ F := inter_subset_left
  have cf : edges G V ⊆ D ∪ pairs X := by
    rintro ⟨i,j⟩ m
    obtain ⟨k,adj⟩ := mem_filter.mp m
    obtain ⟨ij,lt⟩ := mem_filter.mp k
    obtain ⟨a,b⟩ := mem_product.mp ij
    by_cases iv : i = v
    · subst i
      exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _,
        mem_insert_of_mem (mem_filter.mpr ⟨b,adj⟩)⟩,lt⟩)
    by_cases jv : j = v
    · subst j
      exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_of_mem (mem_filter.mpr ⟨a,adj.symm⟩),mem_insert_self _ _⟩,lt⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨sub m,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_erase.mpr ⟨iv,a⟩,mem_erase.mpr ⟨jv,b⟩⟩,lt⟩⟩)
  have np : pairs N ⊆ D.erase e := by
    intro f h
    have z : f ∈ pairs X := pairs_mono (subset_insert v N) h
    exact mem_erase.mpr ⟨fun eq => out (eq ▸ z),mem_inter.mpr ⟨xp z,pairs_mono ns h⟩⟩
  refine ⟨⟨df,fun rev => ?_⟩,(mem_union.mp (cf he)).resolve_right out,?_⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < N.card by exact lt_of_lt_of_le (by decide) big)
    obtain ⟨av,adj⟩ := mem_filter.mp ha
    have k := mem_product.mp (mem_filter.mp (ds (rev (sub (pair_edge hv av adj))))).1
    rcases le_total v a with l|l
    · simpa [pairOf,min_eq_left l] using (mem_erase.mp k.1).1
    simpa [pairOf,max_eq_left l] using (mem_erase.mp k.2).1
  have eq := transfer cf (Subset.trans (union_subset df xp) fs) he (red _ he)
  have keep : (D ∪ pairs X).erase e = D.erase e ∪ pairs X := by
    ext i
    simp only [mem_erase,mem_union]
    have z : i ∈ pairs X → i ≠ e := fun h k => out (k ▸ h)
    tauto
  rw [keep,fill_rank hv ns big (Subset.trans (erase_subset e D) ds) np,
    fill_rank hv ns big ds (Subset.trans np (erase_subset _ _))] at eq
  exact Nat.add_right_cancel eq

end Rigidity.E3.Cyclic
