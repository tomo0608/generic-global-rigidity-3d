module

public import Rigidity.Euclidean3.Covers.NoBlocks

@[expose] public section

/-! Theorem 13. The graph before the fill has exactly the twenty
cross pairs off the star and exactly five edges on the star. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V A W X : Finset (Fin n)} {v : Fin n}
  {L : Blocks n}

lemma thin_inter (h : ∀ X ∈ L, (X ∩ A).card ≤ 1 ∧ (X ∩ W).card ≤ 1) :
    covered L ∩ pairs (A ∪ W) = covered L ∩ cross A W := by
  refine Subset.antisymm ?_ (inter_subset_inter (Subset.refl _) (filter_subset _ _))
  intro e he
  obtain ⟨c,m⟩ := mem_inter.mp he
  obtain ⟨X,k,z⟩ := mem_biUnion.mp c
  obtain ⟨a,b⟩ := h X (List.mem_toFinset.mp k)
  obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp z).1
  have ne := (mem_filter.mp z).2.ne
  refine mem_inter.mpr ⟨c,mem_filter.mpr ⟨m,?_⟩⟩
  obtain ⟨u,w⟩ := mem_product.mp (mem_filter.mp m).1
  rcases mem_union.mp u with l|l <;> rcases mem_union.mp w with r|r
  · exact (ne (card_le_one.mp a _ (mem_inter.mpr ⟨i,l⟩) _ (mem_inter.mpr ⟨j,r⟩))).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  exact (ne (card_le_one.mp b _ (mem_inter.mpr ⟨i,l⟩) _ (mem_inter.mpr ⟨j,r⟩))).elim

lemma SpecialCover.empty (d : SpecialCover G V v A L) (sz : (nbr G V v).card = 5)
    (kernel : Source.ght44) (hg : GGR (fill G {v}) (V.erase v)) : L = [] := by
  obtain ⟨sa,an,sh,thin,cov,eq⟩ := d
  let W := nbr G V v
  let U := V.erase v
  have ws : W ⊆ U := nbr_subset
  have ys : A ∪ W ⊆ U := union_subset (Subset.trans sa sdiff_subset) ws
  have dis : Disjoint A W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sa h)).2
  have yn : (A ∪ W).card = 9 := by rw [card_union_of_disjoint dis,an,sz]
  have overlap : covered L ∩ pairs (A ∪ W) = covered L ∩ cross A W := thin_inter thin
  apply no_blocks kernel hg ys yn sh
  · intro X m
    obtain ⟨a,b⟩ := thin X m
    rw [inter_union_distrib_left]
    exact le_trans (card_union_le _ _) (Nat.add_le_add a b)
  · intro e he
    obtain ⟨z,ne,path⟩ := mem_filter.mp he
    rcases via_single path with r|a|⟨iv,vj⟩
    · exact (ne r).elim
    · rcases mem_union.mp (cov (mem_filter.mpr ⟨z,a⟩)) with k|k
      · exact mem_union_right _ (mem_filter.mp k).1
      exact mem_union_left _ k
    obtain ⟨m,lt⟩ := mem_filter.mp z
    obtain ⟨i,j⟩ := mem_product.mp m
    have l : e.1 ∈ W := mem_filter.mpr ⟨(mem_erase.mp i).2,iv.symm⟩
    have r : e.2 ∈ W := mem_filter.mpr ⟨(mem_erase.mp j).2,vj⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_union_right _ l,mem_union_right _ r⟩,lt⟩)
  · rw [overlap,capacity,yn]
    change 20 + value U L - ((covered L ∩ cross A W).card : ℤ) = capacity U - 1 at eq
    change value U L + _ - _ = capacity U
    omega
  rw [overlap]
  exact independent_sub (Subset.trans (filter_subset _ _) (pairs_mono ys))
    (cross_rank sa ws an sz) inter_subset_right


lemma cross_adj (sa : A ⊆ V \ W) (all : A ∪ W = V)
    (e : edges G V = cross A W) (i) (hi : i ∈ V) (j) (hj : j ∈ V) :
    G.Adj i j ↔ (i ∈ W ↔ j ∉ W) := by
  have dis : Disjoint A W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sa h)).2
  have k (x) (hx : x ∈ V) : x ∈ A ↔ x ∉ W := by
    exact ⟨fun h => (mem_sdiff.mp (sa h)).2,fun h =>
      (mem_union.mp (show x ∈ A ∪ W by rwa [all])).resolve_right h⟩
  constructor
  · intro a
    have t := pair_edge hi hj a
    rw [e] at t
    have b := (mem_filter.mp t).2
    rcases le_total i j with r|r
    · simp only [pairOf,min_eq_left r,max_eq_right r,k i hi,k j hj] at b
      tauto
    simp only [pairOf,min_eq_right r,max_eq_left r,k i hi,k j hj] at b
    tauto
  intro h
  have ne : i ≠ j := by rintro rfl; tauto
  have mem : pairOf i j ∈ edges G V := by
    rw [e]
    by_cases m : i ∈ W
    · rw [pair_symm]
      exact pair_cross dis ((k j hj).mpr (h.mp m)) m
    exact pair_cross dis ((k i hi).mpr m) (by tauto)
  have adj := graphOf_pair mem ne
  rw [graphOf_edges] at adj
  exact adj.2.2

lemma nil_k55 (s : OneStep G V v) (sz : (nbr G V v).card = 5)
    (d : SpecialCover G V v A []) : K55 G V := by
  obtain ⟨sa,an,_,_,cov,eq⟩ := d
  let W := nbr G V v
  let U := V.erase v
  have ws : W ⊆ U := nbr_subset
  have ys : A ∪ W ⊆ U := union_subset (Subset.trans sa sdiff_subset) ws
  have dis : Disjoint A W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sa h)).2
  have yn : (A ∪ W).card = 9 := by rw [card_union_of_disjoint dis,an,sz]
  have un : U.card = 9 := by
    change 20 + value U [] - ((covered [] ∩ cross A W).card : ℤ) = capacity U - 1 at eq
    simp [value,covered,multiplicity,capacity] at eq
    omega
  have all := eq_of_subset_of_card_le ys (by omega)
  have e : edges G U = cross A W := by
    apply eq_of_subset_of_card_le (by simpa [covered] using cov)
    have one : 3 * U.card - 6 - rank G U = 1 := s.2
    have b := rank_bound (show edges G U ⊆ pairs U from filter_subset _ _)
    rw [euclideanRank_edges] at b
    rw [cross_card dis,an,sz]
    omega
  have vn : V.card = 10 := by have : U.card + 1 = V.card := card_erase_add_one s.1.1; omega
  refine ⟨vn,W,⟨Subset.trans ws (erase_subset _ _),?_⟩,sz⟩
  have out : v ∉ W := fun m => (mem_erase.mp (ws m)).1 rfl
  have h (x) (hx : x ∈ V) : x ∈ W ↔ G.Adj v x := by simp [W,nbr,hx]
  intro i hi j hj
  by_cases iv : i = v
  · subst i
    rw [h j hj]
    tauto
  by_cases jv : j = v
  · subst j
    rw [h i hi,SimpleGraph.adj_comm]
    tauto
  exact cross_adj sa all e _ (mem_erase.mpr ⟨iv,hi⟩) _ (mem_erase.mpr ⟨jv,hj⟩)

theorem collapse_of_flats (flat : ∀ {n} (U : Finset (Fin n)), FlatFormula U (euclideanRank U))
    (kernel : Source.ght44) : Statement.collapse := by
  rintro n G V v s ⟨sz,A,d⟩ hg
  obtain ⟨L,h⟩ := special_forward (flat _) s sz d
  exact nil_k55 s sz ((h.empty sz kernel hg) ▸ h)

end Rigidity.E3
