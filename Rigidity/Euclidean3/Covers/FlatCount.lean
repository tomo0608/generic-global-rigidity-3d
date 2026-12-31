module

public import Rigidity.Euclidean3.Covers.FlatOrder

@[expose] public section

/-! A cyclic part of a flat contains an interior vertex at which the
rank drops by at most four. We use the localized split order and sum the
dual ranks of the stars in both directions. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Flat
open Parts
variable {n : ℕ} {G : Graph n} {V A : Finset (Fin n)} {v : Fin n}

lemma Rich.dual (ri : Rich G V) : Ordering.RankFn (E3.dual V (edges G V)) := by
  let E := edges G V
  have es : E ⊆ pairs V := filter_subset _ _
  refine ⟨by simp [E3.dual],fun _ _ => dual_mono es,?_,?_⟩
  · rintro F ⟨e,he⟩
    apply lt_of_lt_of_le _ (dual_mono es (singleton_subset_iff.mpr he))
    by_cases m : e ∈ E
    · obtain ⟨p,adj⟩ := mem_filter.mp m
      obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp p).1
      obtain ⟨X,xs,xn,cl,a,b⟩ := ri _ i _ j adj
      have one : (E \ (E \ {e})).card ≤ 1 := by
        refine (card_le_card (show E \ (E \ {e}) ⊆ {e} from ?_)).trans (by simp)
        intro f h
        simp only [mem_sdiff,mem_singleton] at h ⊢
        tauto
      have k := CoverLift.retain_clique (G := G) sdiff_subset one xs xn.ge cl
        (show e ∈ pairs X from mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,(mem_filter.mp p).2⟩)
      have eq := (mem_filter.mp k).2
      have ins : insert e (E \ {e}) = E := by
        ext f
        by_cases t : f = e <;> simp [t,m]
      rw [ins] at eq
      change 0 < E3.dual V E {e}
      rw [E3.dual,eq,card_singleton]
      change (0:ℤ) < (1:ℕ) + (euclideanRank V (E \ {e}) : ℤ) - euclideanRank V (E \ {e})
      omega
    have eq : E \ {e} = E := sdiff_eq_self_of_disjoint (disjoint_singleton_right.mpr m)
    simp [E3.dual,eq]
  intro F H
  have s := rank_submod (Subset.trans (sdiff_subset (t := F)) es)
    (Subset.trans (sdiff_subset (t := H)) es)
  have i : E \ (F ∩ H) = E \ F ∪ E \ H := by ext; simp only [mem_sdiff,mem_inter,mem_union]; tauto
  have u : E \ (F ∪ H) = E \ F ∩ (E \ H) := by ext; simp only [mem_sdiff,mem_inter,mem_union]; tauto
  have c := card_union_add_card_inter F H
  change E3.dual V E _ + E3.dual V E _ ≤ E3.dual V E _ + E3.dual V E _
  unfold E3.dual
  rw [i,u]
  omega

lemma project {U : Finset (Port n)} (s : SplitAt V (edges G V) U) (size : 5 ≤ V.card)
    (active : ∀ v ∈ V, (nbr G V v).Nonempty) :
    Ordering.Projection linked U Prod.fst G V := by
  refine ⟨symmetric,?_,fun _ a _ b h => s.lift a b h,?_⟩
  · ext i
    constructor
    · intro m
      obtain ⟨x,xu,rfl⟩ := mem_image.mp m
      exact (s.sub _ xu).1
    intro m
    obtain ⟨j,k⟩ := active i m
    obtain ⟨y,a,_,_,b,_⟩ := s.lift m (mem_filter.mp k).1 (mem_filter.mp k).2
    exact mem_image.mpr ⟨y,a,b⟩
  intro x xu
  obtain ⟨v,sub⟩ := s.sub _ xu
  refine le_trans (part_degree size v (filter_subset _ _) sub (s.active _ xu)) (card_le_card ?_)
  intro j m
  obtain ⟨jv,a⟩ := mem_filter.mp m
  obtain ⟨ne,k⟩ := (SimpleGraph.fromRel_adj _ _ _).mp a
  obtain ⟨e,h,b⟩ : ∃ e ∈ x.2, e.1 = j ∨ e.2 = j := by
    rcases k with l|l
    · exact ⟨_,l,.inr rfl⟩
    exact ⟨_,l,.inl rfl⟩
  obtain ⟨y,yu,p,q⟩ := s.full j jv e (mem_filter.mpr ⟨(mem_filter.mp (sub h)).1,b⟩)
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨yu,fun z => ne (z.trans p),e,mem_inter.mpr ⟨h,q⟩⟩,p⟩

lemma local_bound (ri : Rich G V) (active : ∀ v ∈ V, (nbr G V v).Nonempty)
    (size : 5 ≤ V.card) (reg : Interior G V A) :
    2 * dual V (edges G V) (edges G V) + V.card ≤
      (∑ i ∈ V, dual V (edges G V) (starAt (edges G V) i)) + 4 := by
  have h := ri.dual
  obtain ⟨U,s⟩ := exists_split h
  have es : edges G V ⊆ pairs V := filter_subset _ _
  obtain ⟨T,ts,ord,b⟩ := local_order (project s size active) reg
  have d := ord.count h (P := Prod.snd) s.atom (fun _ _ e => e.2)
    (by simpa using (show ∀ x ∈ U, x.2 ⊆ (U.erase x).biUnion Prod.snd
      from fun _ m => s.twice es m))
  simp only [empty_union,union_empty,biUnion_empty,h.zero,s.cover es] at d
  have c := card_sdiff_add_card_eq_card ts
  refine le_trans ?_ (add_le_add s.cost (le_refl 4))
  change _ ≤ (∑ x ∈ U, dual V (edges G V) x.2) + 4
  simp only [zero_add] at d
  have d' : _ ≤ (∑ x ∈ U, dual V (edges G V) x.2) := d
  omega

lemma min_drop (ri : Rich G V) (hv : v ∈ V) (active : (nbr G V v).Nonempty) :
    rank G (V.erase v) + 3 ≤ rank G V := by
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨i,hi⟩ := active
  obtain ⟨T,sub,sz,_⟩ := ri.at_vertex hv hi
  have no : v ∉ T := fun h => (mem_erase.mp (nbr_subset (sub h))).1 rfl
  have inj : Function.Injective (Star.radial (nbr G V v) v p) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun z m => orthogonal hp no (by omega) fun i h => congrFun m ⟨i,sub h⟩
  have inc : LinearMap.range (Star.radial (nbr G V v) v p) ≤ Star.space G V v p :=
    Star.contains hp (fun _ _ _ => rfl) hv
  have d := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj,show Module.finrank ℝ (Point 3) = 3 by simp [Point]] at d
  exact (Nat.add_comm _ _).le.trans ((Nat.add_le_add_right d _).trans (space_bound hp hv))

theorem low_interior (ri : Rich G V) (active : ∀ v ∈ V, (nbr G V v).Nonempty)
    (reg : Interior G V A) : ∃ v ∈ A, rank G V ≤ rank G (V.erase v) + 4 := by
  obtain ⟨v,hv⟩ := reg.2.1
  obtain ⟨i,hi⟩ := active _ (reg.1 hv)
  obtain ⟨X,xs,xn,_⟩ := ri _ (reg.1 hv) _ (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have size := xn.ge.trans (card_le_card xs)
  have total := local_bound ri active size reg
  let E := edges G V
  have es : E ⊆ pairs V := filter_subset _ _
  have z : euclideanRank V ∅ = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using rank_bound (empty_subset (pairs V)))
  have d : dual V E E = (E.card : ℤ) - rank G V := by
    rw [dual,sdiff_self,show (⊥ : Pairs n) = ∅ by rfl,z]
    simp [E,euclideanRank_edges]
  have upper := rank_inc es (Subset.refl _)
  rw [clique_rank size (Subset.refl _) (by omega),show euclideanRank V E = rank G V
    from euclideanRank_edges _ _] at upper
  by_contra! all
  have c : ∑ i ∈ V, (dual V E (starAt E i) + 5) ≤
      ∑ i ∈ V, (((starAt E i).card : ℤ) + if i ∈ V \ A then 2 else 0) := by
    apply sum_le_sum
    intro i m
    have step : dual V E (starAt E i) =
        ((starAt E i).card : ℤ) + rank G (V.erase i) - rank G V := by
      unfold E dual
      rw [star_complement,rank_inside (erase_subset _ _),euclideanRank_edges]
    rw [step]
    by_cases k : i ∈ A
    · have := all i k
      rw [if_neg (by simp [k])]
      omega
    have := min_drop ri m (active _ m)
    rw [if_pos (mem_sdiff.mpr ⟨m,k⟩)]
    omega
  rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum,star_total es,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at c
  rw [d] at total
  have b := reg.2.2.1
  change _ ≤ (∑ i ∈ V, dual V E (starAt E i)) + 4 at total
  omega

end Rigidity.E3.Flat
