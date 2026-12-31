module

public import Rigidity.Euclidean3.Covers.CoverLiftRank

@[expose] public section

/-! Section 11, Theorem 19. Lift one vertex at a time and retain the
large-clique property. This also proves connectivity without any rank
hypothesis, by testing the torsos on exactly five vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
open CoverLift
variable {n : ℕ} {G : Graph n} {V B : Finset (Fin n)}

theorem CoverTest.no_torso_obstruction (h : CoverTest G V) (sub : B ⊆ V) (big : 5 ≤ B.card) :
    ∀ L, ¬ Obstruction (torso G V B) B L := by
  intro L old
  obtain ⟨M,m⟩ := lift_torso sub big old
  exact m.refute h

lemma CoverLift.five_complete (big : B.card = 5) (good : ∀ L, ¬ Obstruction G B L) :
    Clique G B := by
  by_contra no
  have strict : edges G B ⊂ pairs B := by
    refine ⟨filter_subset _ _,fun rev => no ?_⟩
    intro i hi j hj ne
    have adj := (mem_filter.mp (rev (pair_mem hi hj ne))).2
    rcases lt_or_gt_of_ne ne with l|l
    · simpa [pairOf,min_eq_left l.le,max_eq_right l.le] using adj
    apply SimpleGraph.Adj.symm
    simpa [pairOf,min_eq_right l.le,max_eq_left l.le] using adj
  refine good [] ⟨⟨by simp,by simp,by simp⟩,by simp,?_,?_⟩
  · intro X xs xn cl
    have eq : X = B := eq_of_subset_of_card_le xs (big.le.trans xn)
    exact (no (eq ▸ cl)).elim
  have bound := card_lt_card strict
  have sz := pairs_twice B
  rw [big] at sz
  simp [covered,value,multiplicity,capacity,big]
  omega

/-- Any two vertices separated by at most three others would give a missing
edge in a five-vertex torso, hence a cover costing at most nine. -/
theorem CoverTest.connected (h : CoverTest G V) (big : 5 ≤ V.card) : Conn G V 4 := by
  refine ⟨big,?_⟩
  intro S ss small i hi j hj
  by_cases eq : i = j
  · subst j
    exact .refl _
  have sub := insert_subset (mem_sdiff.mp hi).1 (insert_subset (mem_sdiff.mp hj).1 ss)
  have bound : (insert i (insert j S)).card ≤ 5 := by
    have a := card_insert_le i (insert j S)
    have b := card_insert_le j S
    omega
  obtain ⟨B,inc,bs,bn⟩ := exists_subsuperset_card_eq sub bound big
  have cl := five_complete bn (h.no_torso_obstruction bs bn.ge)
  have adj := cl i (inc (by simp)) j (inc (by simp)) eq
  have sb : S ⊆ B := Subset.trans (subset_insert _ _) (Subset.trans (subset_insert _ _) inc)
  exact adj.2.mono (sdiff_subset_sdiff (Subset.refl _) sb)

/-- The flat formula is needed only on the vertices of the selected torso. -/
theorem CoverTest.torso_rr (h : CoverTest G V) (sub : B ⊆ V) (big : 5 ≤ B.card)
    (flat : FlatFormula B (euclideanRank B)) : RR (torso G V B) B :=
  CoverLift.redundant flat big (h.no_torso_obstruction sub big)

theorem CoverTest.torso_condition (h : CoverTest G V) (big : 5 ≤ V.card) (exc : ¬ K55 G V)
    (flat : ∀ B ⊆ V, 5 ≤ B.card → FlatFormula B (euclideanRank B)) :
    TorsoCondition G V :=
  ⟨h.connected big,exc,fun B bs bn => h.torso_rr bs bn (flat B bs bn)⟩

theorem necessity_of_torso (tor : Statement.torsoCriterion) : Necessity := by
  intro n G V big hg
  have t := (tor G V big).mp hg
  exact ⟨t.1,t.redundant,t.2.1⟩

/-- Theorem 19 from the flat formula and Theorem 1. -/
theorem cover_of_flats (flat : ∀ {n} (U : Finset (Fin n)), FlatFormula U (euclideanRank U))
    (tor : Statement.torsoCriterion) : Statement.coverCriterion := by
  have hend : Source.hendrickson := by
    intro n G V big hg
    have t := (tor G V big).mp hg
    exact ⟨t.1,t.redundant⟩
  intro n G V big exc
  exact ⟨cover_necessary hend local_cover_bound big,fun h =>
    (tor G V big).mpr (h.torso_condition big exc (fun B _ _ => flat B))⟩

/-- Theorem 18 via Theorem 19 and the last block of a nontrivial shell. -/
theorem five_of_flats (flat : ∀ {n} (U : Finset (Fin n)), FlatFormula U (euclideanRank U))
    (tor : Statement.torsoCriterion) : Statement.fiveConnected :=
  five_of_cover local_cover_bound (necessity_of_torso tor) (cover_of_flats flat tor)

end Rigidity.E3
