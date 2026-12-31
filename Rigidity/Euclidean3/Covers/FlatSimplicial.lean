module

public import Rigidity.Euclidean3.Covers.FlatCount

@[expose] public section

/-! A nonempty flat covered by five-cliques has a simplicial vertex.
Restrict to a smallest nonempty region with at most three outside neighbours.
Keep precisely the edges witnessed by five-cliques in the enlarged region. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Flat
open Ordering
variable {n : ℕ} {G : Graph n} {V B : Finset (Fin n)}

def core (G : Graph n) (B : Finset (Fin n)) : Graph n where
  Adj i j := G.Adj i j ∧ ∃ X ⊆ B, X.card = 5 ∧ Clique G X ∧ i ∈ X ∧ j ∈ X
  symm := by
    constructor
    rintro _ _ ⟨a,X,s,t,c,i,j⟩
    exact ⟨a.symm,X,s,t,c,j,i⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma core_rich (G : Graph n) (B : Finset (Fin n)) : Rich (core G B) B := by
  rintro i _ j _ ⟨_,X,s,t,c,a,b⟩
  exact ⟨X,s,t,fun x hx y hy ne => ⟨c x hx y hy ne,X,s,t,c,hx,hy⟩,a,b⟩

lemma low_region (ri : Rich G V) (ne : (edges G V).Nonempty) :
    ∃ B ⊆ V, ∃ v ∈ B, (nbr G V v).Nonempty ∧ nbr G V v ⊆ nbr (core G B) B v ∧
      rank (core G B) B ≤ rank (core G B) (B.erase v) + 4 := by
  let U := V.filter fun v => (nbr G V v).Nonempty
  have us : U ⊆ V := filter_subset _ _
  have un : U.Nonempty := by
    obtain ⟨⟨i,j⟩,m⟩ := ne
    obtain ⟨p,a⟩ := mem_filter.mp m
    obtain ⟨iv,jv⟩ := mem_product.mp (mem_filter.mp p).1
    exact ⟨i,mem_filter.mpr ⟨iv,j,mem_filter.mpr ⟨jv,a⟩⟩⟩
  have closed : Boundary G.Adj V U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i h
    obtain ⟨k,j,hj,adj⟩ := mem_filter.mp h
    obtain ⟨iv,out⟩ := mem_sdiff.mp k
    exact out (mem_filter.mpr ⟨iv,j,mem_filter.mpr ⟨us hj,adj⟩⟩)
  let P := fun A : Finset (Fin n) => A.Nonempty ∧ (Boundary G.Adj V A).card ≤ 3
  obtain ⟨A,m,minA⟩ := exists_min_image (U.powerset.filter P) card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),un,by simp [closed]⟩⟩
  obtain ⟨a,an,small⟩ := mem_filter.mp m
  have au := mem_powerset.mp a
  let B := A ∪ Boundary G.Adj V A
  let H := core G B
  have bs : B ⊆ V := union_subset (Subset.trans au us) (Subset.trans (filter_subset _ _) sdiff_subset)
  have keep (i) (hi : i ∈ A) (j) (hj : j ∈ V) (adj : G.Adj i j) : j ∈ B ∧ H.Adj i j := by
    obtain ⟨X,xs,sz,cl,ix,jx⟩ := ri _ (us (au hi)) _ hj adj
    have xb : X ⊆ B := by
      intro k hk
      by_cases ka : k ∈ A
      · exact mem_union_left _ ka
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xs hk,ka⟩,i,hi,
        cl _ hk _ ix (fun e => ka (e.symm ▸ hi))⟩)
    exact ⟨xb jx,adj,X,xb,sz,cl,ix,jx⟩
  have inc (i) (hi : i ∈ A) : nbr G V i ⊆ nbr H B i := by
    intro j hj
    obtain ⟨jv,adj⟩ := mem_filter.mp hj
    exact mem_filter.mpr (keep i hi j jv adj)
  have active : ∀ i ∈ B, (nbr H B i).Nonempty := by
    intro i hi
    rcases mem_union.mp hi with ia|bd
    · exact ((mem_filter.mp (au ia)).2).mono (inc i ia)
    obtain ⟨iv,j,ja,adj⟩ := mem_filter.mp bd
    exact ⟨j,mem_filter.mpr ⟨mem_union_left _ ja,(keep j ja i (mem_sdiff.mp iv).1 adj.symm).2.symm⟩⟩
  have reg : Interior H B A := by
    refine ⟨subset_union_left,an,(card_le_card ?_).trans small,?_⟩
    · intro i hi
      obtain ⟨m,out⟩ := mem_sdiff.mp hi
      exact (mem_union.mp m).resolve_left out
    intro W wa wn
    have inc' : Boundary G.Adj V W ⊆ Boundary H.Adj B W := by
      intro i hi
      obtain ⟨m,j,jw,adj⟩ := mem_filter.mp hi
      obtain ⟨iv,out⟩ := mem_sdiff.mp m
      obtain ⟨ib,h⟩ := keep _ (wa.1 jw) _ iv adj.symm
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ib,out⟩,j,jw,h.symm⟩
    apply le_trans _ (card_le_card inc')
    by_contra! bad
    exact not_le_of_gt (card_lt_card wa) (minA W (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans wa.1 au),wn,by omega⟩))
  obtain ⟨v,va,low⟩ := low_interior (core_rich G B) active reg
  exact ⟨B,bs,v,mem_union_left _ va,(mem_filter.mp (au va)).2,inc v va,low⟩

theorem simplicial (ri : Rich G V) (ne : (edges G V).Nonempty)
    (flat : RankClosure V (euclideanRank V) (edges G V) = edges G V) :
    ∃ v ∈ V, 4 ≤ (nbr G V v).card ∧ Clique G (nbr G V v) := by
  obtain ⟨B,bs,v,vb,⟨a,ha⟩,inc,low⟩ := low_region ri ne
  obtain ⟨T,sub,sz,_⟩ := ri.at_vertex (bs vb) ha
  refine ⟨v,bs vb,sz.ge.trans (card_le_card sub),?_⟩
  intro i hi j hj neq
  obtain ⟨p,hp⟩ := generic_exists n
  have k : Closed G V i j := by
    apply (closed_iff hp (mem_filter.mp hi).1 (mem_filter.mp hj).1 neq).mpr
    intro u h
    have fix : FixedAt (core G B) B p u := fun x hx y hy adj => h x (bs hx) y (bs hy) adj.1
    exact fixed_neighbours hp vb (core_rich G B) low fix (inc hi) (inc hj)
  have m := (pair_closed (mem_filter.mp hi).1 (mem_filter.mp hj).1 neq).mpr k
  rw [flat] at m
  have adj := (mem_filter.mp m).2
  rcases le_total i j with l|l
  · simpa [pairOf,min_eq_left l,max_eq_right l] using adj
  apply SimpleGraph.Adj.symm
  simpa [pairOf,min_eq_right l,max_eq_left l] using adj

end Rigidity.E3.Flat
