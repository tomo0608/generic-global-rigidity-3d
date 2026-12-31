module

public import Rigidity.Euclidean3.Covers.CoverLiftStep

@[expose] public section

/-! A nonrigid graph, or a nonrigid single-edge deletion, produces a
liftable obstruction by the sharp formula for flats. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.CoverLift

variable {n : ℕ} {G : Graph n} {V X : Finset (Fin n)} {D F : Pairs n}

lemma maximal (xs : X ⊆ V) (xn : 5 ≤ X.card) (xp : pairs X ⊆ F) :
    ∃ Y, MaxClique V F Y ∧ X ⊆ Y := by
  let T := V.powerset.filter fun Y => X ⊆ Y ∧ pairs Y ⊆ F
  have tx : X ∈ T := mem_filter.mpr ⟨mem_powerset.mpr xs,Subset.refl _,xp⟩
  obtain ⟨Y,hy,maxY⟩ := exists_max_image T card ⟨_,tx⟩
  obtain ⟨ys,xy,yp⟩ := mem_filter.mp hy
  refine ⟨Y,⟨mem_powerset.mp ys,xn.trans (card_le_card xy),yp,?_⟩,xy⟩
  intro Z zs yz zp
  exact (eq_of_subset_of_card_le yz
    (maxY Z (mem_filter.mpr ⟨mem_powerset.mpr zs,Subset.trans xy yz,zp⟩))).symm

lemma retain_clique (ds : D ⊆ edges G V) (one : (edges G V \ D).card ≤ 1)
    (xs : X ⊆ V) (xn : 5 ≤ X.card) (cl : Clique G X) :
    pairs X ⊆ RankClosure V (euclideanRank V) D := by
  have sub : D ⊆ pairs V := Subset.trans ds (filter_subset _ _)
  have m := euclidean_matroid V
  rintro ⟨i,j⟩ he
  by_cases hd : (i,j) ∈ D
  · exact m.closure_sub sub hd
  have edge := clique_pairs xs cl he
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp he).1
  have st : ({i,j} : Finset (Fin n)) ⊆ X := insert_subset a (singleton_subset_iff.mpr b)
  obtain ⟨Y,sy,ys,yn⟩ := exists_subsuperset_card_eq st (card_le_two.trans (by decide : 2 ≤ 5)) xn
  have ey : (i,j) ∈ pairs Y := mem_filter.mpr ⟨mem_product.mpr
    ⟨sy (by simp),sy (by simp)⟩,(mem_filter.mp he).2⟩
  have rest : (pairs Y).erase (i,j) ⊆ D := by
    intro e h
    obtain ⟨ne,k⟩ := mem_erase.mp h
    by_contra out
    exact ne (card_le_one.mp one _ (mem_sdiff.mpr ⟨clique_pairs xs cl (pairs_mono ys k),out⟩)
      _ (mem_sdiff.mpr ⟨edge,hd⟩))
  have ev := pairs_mono xs he
  exact mem_filter.mpr ⟨ev,le_antisymm (m.add_complete sub (Subset.trans ys xs) yn _ ey rest)
    (rank_inc (subset_insert _ _) (insert_subset ev sub))⟩

lemma obstruction_of_rank (flat : FlatFormula V (euclideanRank V)) (big : 5 ≤ V.card)
    (ds : D ⊆ edges G V) (one : (edges G V \ D).card ≤ 1)
    (bad : euclideanRank V D < 3 * V.card - 6) : ∃ L, Obstruction G V L := by
  let F := RankClosure V (euclideanRank V) D
  have m := euclidean_matroid V
  have sub : D ⊆ pairs V := Subset.trans ds (filter_subset _ _)
  have fs : F ⊆ pairs V := filter_subset _ _
  have df : D ⊆ F := m.closure_sub sub
  obtain ⟨L,sh,mc,eq⟩ := flat F fs (m.closure_flat sub)
  have same : euclideanRank V F = euclideanRank V D := m.closure_rank sub
  refine ⟨L,sh.weaken,?_,?_,?_⟩
  · intro h
    have lo := rank_inc ((mc V).mp h).2.2.1 fs
    rw [clique_rank big (Subset.refl _) (by omega),same] at lo
    omega
  · intro X xs xn cl
    obtain ⟨Y,maxY,xy⟩ := maximal xs xn (retain_clique ds one xs xn cl)
    exact ⟨Y,(mc Y).mpr maxY,xy⟩
  have le : edges G V \ covered L ⊆ (F \ covered L) ∪ (edges G V \ D) := by
    intro e h
    obtain ⟨edge,out⟩ := mem_sdiff.mp h
    by_cases hd : e ∈ D
    · exact mem_union_left _ (mem_sdiff.mpr ⟨df hd,out⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨edge,hd⟩)
  have := (card_le_card le).trans (card_union_le _ _)
  unfold capacity
  omega

lemma full_rank (flat : FlatFormula V (euclideanRank V)) (big : 5 ≤ V.card)
    (good : ∀ L, ¬ Obstruction G V L)
    (ds : D ⊆ edges G V) (one : (edges G V \ D).card ≤ 1) :
    euclideanRank V D = 3 * V.card - 6 := by
  have up := rank_inc (Subset.trans ds (show edges G V ⊆ pairs V from filter_subset _ _))
    (Subset.refl _)
  rw [clique_rank big (Subset.refl _) (by omega)] at up
  refine le_antisymm up (le_of_not_gt fun lt => ?_)
  obtain ⟨L,h⟩ := obstruction_of_rank flat big ds one lt
  exact good L h

theorem redundant (flat : FlatFormula V (euclideanRank V)) (big : 5 ≤ V.card)
    (good : ∀ L, ¬ Obstruction G V L) : RR G V := by
  have r := full_rank flat big good (Subset.refl _) (by simp)
  rw [euclideanRank_edges] at r
  refine ⟨⟨by omega,r⟩,?_⟩
  intro i hi j hj adj
  let e := pairOf i j
  have he : e ∈ edges G V := pair_edge hi hj adj
  have one : (edges G V \ (edges G V \ {e})).card ≤ 1 := by
    refine (card_le_card (show edges G V \ (edges G V \ {e}) ⊆ {e} from ?_)).trans (by simp)
    intro f h
    simp only [mem_sdiff,mem_singleton] at h ⊢
    tauto
  have d := full_rank flat big good sdiff_subset one
  rw [rank_drop G V e he] at d
  have eq : dropEdge G e.1 e.2 = dropEdge G i j := by
    have same : s(e.1,e.2) = s(i,j) := by
      rcases le_total i j with l|l
      · simp [e,pairOf,min_eq_left l,max_eq_right l]
      simp [e,pairOf,min_eq_right l,max_eq_left l,Sym2.eq_swap]
    unfold dropEdge
    rw [same]
  rw [eq] at d
  exact ⟨by omega,d⟩

end Rigidity.E3.CoverLift
