module

public import Rigidity.Euclidean3.Geometry.SmallStar

@[expose] public section

/-! Assemble the atomic parts of the incident edge sets. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
namespace Parts
abbrev Port (n : ℕ) := Fin n × Pairs n
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {E : Pairs n}
  {i j : Fin n} {U : Finset (Port n)} {x : Port n}

def linked (x y : Port n) := x.1 ≠ y.1 ∧ (x.2 ∩ y.2).Nonempty

structure SplitAt (V : Finset (Fin n)) (E : Pairs n) (U : Finset (Port n)) : Prop where
  sub : ∀ x ∈ U, x.1 ∈ V ∧ x.2 ⊆ starAt E x.1
  full : ∀ i ∈ V, ∀ e ∈ starAt E i, ∃ x ∈ U, x.1 = i ∧ e ∈ x.2
  atom : ∀ x ∈ U, Ordering.Atom (dual V E) x.2
  active : ∀ x ∈ U, dual V E (starAt E x.1 \ x.2) < dual V E (starAt E x.1)
  cost : (∑ x ∈ U, dual V E x.2) ≤ ∑ i ∈ V, dual V E (starAt E i)

lemma exists_split (h : Ordering.RankFn (dual V E)) : ∃ U, SplitAt V E U := by
  choose L eq bound good using fun i => h.parts (starAt E i)
  let H := fun i => (L i).image (fun F => (i,F))
  let S := V.biUnion H
  have mem (x : Port n) : x ∈ S ↔ x.1 ∈ V ∧ x.2 ∈ L x.1 := by
    rcases x with ⟨i,F⟩
    simp [S,H]
  refine ⟨S,fun x m => ⟨((mem _).mp m).1,(good _ _ ((mem _).mp m).2).1⟩,?_,
    fun x m => (good _ _ ((mem _).mp m).2).2.2.1,
    fun x m => (good _ _ ((mem _).mp m).2).2.2.2,?_⟩
  · intro i hi e he
    rw [← eq i] at he
    obtain ⟨F,m,k⟩ := mem_biUnion.mp he
    exact ⟨(i,F),(mem _).mpr ⟨hi,m⟩,rfl,k⟩
  have dis : (V : Set (Fin n)).PairwiseDisjoint H := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨F,_,rfl⟩ := mem_image.mp a
    obtain ⟨D,_,z⟩ := mem_image.mp b
    exact ne (congrArg Prod.fst z.symm)
  unfold S
  rw [sum_biUnion dis]
  apply sum_le_sum
  intro i _
  unfold H
  rw [sum_image (by intro a _ b _ e; exact congrArg Prod.snd e)]
  exact bound i

lemma SplitAt.ends (s : SplitAt V E U) (es : E ⊆ pairs V) {e} (m : e ∈ E) :
    ∃ x ∈ U, ∃ y ∈ U, x.1 = e.1 ∧ y.1 = e.2 ∧ e ∈ x.2 ∧ e ∈ y.2 := by
  obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp (es m)).1
  obtain ⟨x,xu,a,b⟩ := s.full _ i e (mem_filter.mpr ⟨m,.inl rfl⟩)
  obtain ⟨y,yu,c,d⟩ := s.full _ j e (mem_filter.mpr ⟨m,.inr rfl⟩)
  exact ⟨x,xu,y,yu,a,c,b,d⟩

lemma SplitAt.cover (s : SplitAt V E U) (es : E ⊆ pairs V) :
    U.biUnion Prod.snd = E := by
  ext e
  constructor
  · intro m
    obtain ⟨x,h,k⟩ := mem_biUnion.mp m
    exact (mem_filter.mp ((s.sub x h).2 k)).1
  intro m
  obtain ⟨x,xu,_,_,_,_,k,_⟩ := s.ends es m
  exact mem_biUnion.mpr ⟨x,xu,k⟩

lemma SplitAt.twice (s : SplitAt V E U) (es : E ⊆ pairs V) (m : x ∈ U) :
    x.2 ⊆ (U.erase x).biUnion Prod.snd := by
  intro e k
  have h := (mem_filter.mp ((s.sub _ m).2 k)).1
  obtain ⟨a,au,b,bu,i,j,p,q⟩ := s.ends es h
  by_cases ne : a = x
  · subst a
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨fun z => (mem_filter.mp (es h)).2.ne
      (i.symm.trans ((congrArg Prod.fst z.symm).trans j)),bu⟩,q⟩
  exact mem_biUnion.mpr ⟨a,mem_erase.mpr ⟨ne,au⟩,p⟩

lemma symmetric : Symmetric (linked (n := n)) := by
  rintro x y ⟨ne,e,m⟩
  exact ⟨ne.symm,e,by rwa [inter_comm]⟩

lemma SplitAt.lift (s : SplitAt V (edges G V) U) (hi : i ∈ V) (hj : j ∈ V)
    (a : G.Adj i j) : ∃ x ∈ U, ∃ y ∈ U, x.1 = i ∧ y.1 = j ∧ linked x y := by
  have l (u v) (hu : u ∈ V) (hv : v ∈ V) (r : G.Adj u v) (lt : u < v) :
      ∃ x ∈ U, ∃ y ∈ U, x.1 = u ∧ y.1 = v ∧ linked x y := by
    have m : (u,v) ∈ edges G V :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,lt⟩,r⟩
    obtain ⟨x,xu,y,yu,p,q,e,f⟩ := s.ends (filter_subset _ _) m
    exact ⟨x,xu,y,yu,p,q,fun z => lt.ne (p.symm.trans (z.trans q)),_,mem_inter.mpr ⟨e,f⟩⟩
  rcases lt_or_gt_of_ne a.ne with lt|lt
  · exact l i j hi hj a lt
  obtain ⟨x,xu,y,yu,p,q,h⟩ := l j i hj hi a.symm lt
  exact ⟨y,yu,x,xu,q,p,symmetric h⟩

lemma SplitAt.projection (s : SplitAt V (edges G V) U) (hc : Conn G V 4) :
    Ordering.Projection linked U Prod.fst G V := by
  refine ⟨symmetric,?_,fun _ a _ b h => s.lift a b h,?_⟩
  · ext i
    constructor
    · intro m
      obtain ⟨x,xu,rfl⟩ := mem_image.mp m
      exact (s.sub _ xu).1
    intro m
    obtain ⟨j,k⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (hc.degree m))
    obtain ⟨y,a,_,_,b,_⟩ := s.lift m (mem_filter.mp k).1 (mem_filter.mp k).2
    exact mem_image.mpr ⟨y,a,b⟩
  intro x xu
  obtain ⟨v,sub⟩ := s.sub _ xu
  refine le_trans (part_degree hc.1 v (filter_subset _ _) sub (s.active _ xu)) (card_le_card ?_)
  intro j m
  obtain ⟨jv,a⟩ := mem_filter.mp m
  obtain ⟨ne,k⟩ := (SimpleGraph.fromRel_adj _ _ _).mp a
  obtain ⟨e,h,b⟩ : ∃ e ∈ x.2, e.1 = j ∨ e.2 = j := by
    rcases k with l|l
    · exact ⟨_,l,.inr rfl⟩
    exact ⟨_,l,.inl rfl⟩
  obtain ⟨y,yu,p,q⟩ := s.full j jv e (mem_filter.mpr ⟨(mem_filter.mp (sub h)).1,b⟩)
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨yu,fun z => ne (z.trans p),e,mem_inter.mpr ⟨h,q⟩⟩,p⟩

theorem dual_bound (hc : Conn G V 4) (hr : RR G V) :
    2 * dual V (edges G V) (edges G V) + V.card ≤
      (∑ i ∈ V, dual V (edges G V) (starAt (edges G V) i)) + 2 := by
  obtain ⟨U,s⟩ := exists_split (dual_rank hr)
  have es : edges G V ⊆ pairs V := filter_subset _ _
  have k := Ordering.bidirectional (s.projection hc) hc (dual_rank hr) (P := Prod.snd)
    s.atom (fun _ _ e => e.2) (fun _ m => s.twice es m)
  rw [s.cover es] at k
  exact k.trans (add_le_add s.cost le_rfl)

end Parts
end Rigidity.E3
