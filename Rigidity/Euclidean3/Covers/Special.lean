module

public import Rigidity.Euclidean3.Elimination.StarBound
public import Rigidity.Euclidean3.LocalRigidity.Maximality

@[expose] public section

/-! Theorem 11. Only the existence of a sharp flat decomposition
is used to produce the cover. The reverse implication is unconditional. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V A W X : Finset (Fin n)} {v : Fin n}

lemma CommonFour.cross_sub (d : CommonFour G V W A) :
    cross A W ⊆ RankClosure V (euclideanRank V) (edges G V) := by
  rintro ⟨i,j⟩ mem
  obtain ⟨k,h⟩ := mem_filter.mp mem
  have lt : i < j := (mem_filter.mp k).2
  have z : pairOf i j = (i,j) := by simp [pairOf,min_eq_left lt.le,max_eq_right lt.le]
  rw [← z]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · have c := d.2.2 _ a _ b
    exact (pair_closed c.2.1 c.2.2.1 c.1).mpr c
  have c := d.2.2 _ b _ a
  rw [pair_symm]
  exact (pair_closed c.2.1 c.2.2.1 c.1).mpr c

lemma CommonFour.thin (d : CommonFour G V W A) (ws : W ⊆ V) (sz : W.card = 5)
    (miss : (missing G V W).Nonempty)
    (x : MaxClique V (RankClosure V (euclideanRank V) (edges G V)) X) :
    (X ∩ A).card ≤ 1 ∧ (X ∩ W).card ≤ 1 := by
  have k (i) (hi : i ∈ X) (j) (hj : j ∈ X) (ne : i ≠ j) :
      Closed G V i j := (pair_closed (x.1 hi) (x.1 hj) ne).mp (x.2.2.1 (pair_mem hi hj ne))
  constructor <;> apply le_of_not_gt <;> intro h <;>
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h <;>
    obtain ⟨ix,a⟩ := mem_inter.mp hi <;> obtain ⟨jx,b⟩ := mem_inter.mp hj
  · exact d.no_side ws sz miss ne (.inr ⟨a,b⟩) (k i ix j jx ne)
  exact d.no_side ws sz miss ne (.inl ⟨a,b⟩) (k i ix j jx ne)

theorem special_forward (flat : FlatFormula (V.erase v) (euclideanRank (V.erase v)))
    (s : OneStep G V v) (sz : (nbr G V v).card = 5)
    (d : CommonFour G (V.erase v) (nbr G V v) A) :
    ∃ L, SpecialCover G V v A L := by
  let U := V.erase v
  let W := nbr G V v
  let E := edges G U
  let F := RankClosure U (euclideanRank U) E
  have m := euclidean_matroid U
  have es : E ⊆ pairs U := filter_subset _ _
  have fs : F ⊆ pairs U := filter_subset _ _
  have ef : E ⊆ F := m.closure_sub es
  obtain ⟨L,sh,cl,eq⟩ := flat F fs (m.closure_flat es)
  have r : euclideanRank U F = rank G U :=
    (m.closure_rank es).trans (euclideanRank_edges G U)
  rw [r] at eq
  have a := singles_cross s d sz fs ef d.cross_sub sh eq
  refine ⟨L,d.1,d.2.1,sh,fun X hx => d.thin nbr_subset sz (missing_star s) ((cl X).mp hx),?_,?_⟩
  · intro x hx
    by_cases h : x ∈ covered L
    · exact mem_union_right _ h
    exact mem_union_left _ (a (mem_sdiff.mpr ⟨ef hx,h⟩))
  have equal : F \ covered L = cross A W \ covered L :=
    Subset.antisymm (fun _ h => mem_sdiff.mpr ⟨a h,(mem_sdiff.mp h).2⟩)
      (sdiff_subset_sdiff d.cross_sub (Subset.refl _))
  have dis : Disjoint A W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (d.1 h)).2
  have count := card_sdiff_add_card_inter (cross A W) (covered L)
  have wn : W.card = 5 := sz
  rw [inter_comm,cross_card dis,d.2.1,wn] at count
  have one : 3 * U.card - 6 - rank G U = 1 := s.2
  rw [equal] at eq
  change (rank G U : ℤ) = (cross A W \ covered L).card + value U L at eq
  change 20 + value U L - ((covered L ∩ cross A W).card : ℤ) = 3 * (U.card : ℤ) - 6 - 1
  omega

theorem special_of_flats (flat : ∀ {n} (U : Finset (Fin n)), FlatFormula U (euclideanRank U))
    (cgt : Source.cgt210) : Statement.special := by
  intro n G V v hv hc hr sz
  have step (h : freedom G V v = 1) : OneStep G V v := ⟨⟨hv,hc,hr,h.le⟩,h⟩
  refine ⟨⟨?_,?_⟩,fun h => ⟨h.2.not_global cgt (step h.1),h.2.unique (step h.1)⟩⟩
  · rintro ⟨one,_,A,d⟩
    exact ⟨A,special_forward (flat _) (step one) sz d⟩
  rintro ⟨A,L,h⟩
  exact special_reverse hc hr hv sz h

end Rigidity.E3
