module

public import Rigidity.Euclidean3.Geometry.PairSets

@[expose] public section

/-! The cover-to-geometry implication of Theorem 11 uses only rank
submodularity, the five-point circuit and redundancy. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W A : Finset (Fin n)} {v : Fin n} {L : Blocks n}
  {E P : Pairs n}

lemma shell_plus (size : 5 ≤ V.card) (sh : Shell V 3 L)
    (es : E ⊆ pairs V) (cov : E ⊆ P ∪ covered L) :
    (euclideanRank V E : ℤ) ≤ (P \ covered L).card + value V L := by
  have m := euclidean_matroid V
  obtain ⟨s,b⟩ := m.shell_bound size sh (Subset.refl _)
  have u := m.rank_step (union_subset s es) (show covered L ⊆ covered L ∪ E from subset_union_left)
  have l := rank_inc (show E ⊆ covered L ∪ E from subset_union_right) (union_subset s es)
  have h : (covered L ∪ E) \ covered L ⊆ P \ covered L := by
    intro x hx
    obtain ⟨k,z⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp (cov ((mem_union.mp k).resolve_left z))).resolve_right z,z⟩
  have c := card_le_card h
  omega

lemma one_lower (hc : Conn G V 4) (hr : RR G V) (hv : v ∈ V)
    (sz : (nbr G V v).card = 5) : freedom G V v ≤ 1 := by
  have a := star_rank hc.1 hr.1 hv
  rw [star_card hv,sz] at a
  have ne : (starAt (edges G V) v).Nonempty := card_pos.mp (by rw [star_card hv,sz]; decide)
  have b := (dual_rank hr).pos _ ne
  omega

lemma SpecialCover.lower (d : SpecialCover G V v A L) (sz : (nbr G V v).card = 5) :
    9 ≤ (V.erase v).card := by
  have a := d.1
  have b := d.2.1
  have h := card_le_card a
  rw [card_sdiff_of_subset (show nbr G V v ⊆ V.erase v from nbr_subset),sz,b] at h
  omega

theorem special_reverse (hc : Conn G V 4) (hr : RR G V) (hv : v ∈ V)
    (sz : (nbr G V v).card = 5) (d : SpecialCover G V v A L) :
    freedom G V v = 1 ∧ Bv G V v := by
  have big := d.lower sz
  obtain ⟨sub,an,sh,_,cov,eq⟩ := d
  let W := nbr G V v
  let H := V.erase v
  let P := cross A W
  let E := edges G H
  have dis : Disjoint A W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2
  have ws : W ⊆ H := nbr_subset
  have as' : A ⊆ H := Subset.trans sub sdiff_subset
  have es : E ⊆ pairs H := filter_subset _ _
  have ps : P ⊆ pairs H := Subset.trans (filter_subset _ _) (pairs_mono (union_subset as' ws))
  have k : P.card = 20 := by rw [show P = _ from rfl,cross_card dis,an,sz]
  have u := shell_plus (P := P) (V := H) (by change 9 ≤ H.card at big; omega) sh.weaken
    (union_subset es ps) (union_subset cov subset_union_left)
  have cnt := card_sdiff_add_card_inter P (covered L)
  rw [inter_comm] at cnt
  have lo := rank_inc (show E ⊆ E ∪ P from subset_union_left) (union_subset es ps)
  have rl : euclideanRank H E = rank G H := euclideanRank_edges _ _
  have low : 3 * H.card - 6 - rank G H ≤ 1 := one_lower hc hr hv sz
  change 20 + value H L - ((covered L ∩ P).card : ℤ) = capacity H - 1 at eq
  unfold capacity at eq
  change 9 ≤ H.card at big
  have one : 3 * H.card - 6 - rank G H = 1 := by omega
  refine ⟨one,sz,A,sub,an,fun i hi j hj => ?_⟩
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp dis hi hj
  apply (pair_closed (as' hi) (ws hj) ne).mp
  have mem : pairOf i j ∈ P := pair_cross dis hi hj
  have l := rank_inc (insert_subset (mem_union_right E mem) (show E ⊆ E ∪ P from subset_union_left))
    (union_subset es ps)
  have r := rank_inc (subset_insert (pairOf i j) E) (insert_subset (ps mem) es)
  exact mem_filter.mpr ⟨ps mem,by change euclideanRank H (insert (pairOf i j) E) = euclideanRank H E; omega⟩

end Rigidity.E3
