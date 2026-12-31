module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Rigidity.Euclidean3.Covers.Cover
public import Rigidity.Euclidean3.Geometry.Anchors

@[expose] public section

/-! The two rank models in JT and CJT. The ground set consists of ordered
representatives i < j. All matroid axioms and comparisons are confined to it. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V X : Finset (Fin n)} {F D : Pairs n}

def graphOf (F : Pairs n) : Graph n := SimpleGraph.fromRel fun i j => (i,j) ∈ F

def euclideanRank (V : Finset (Fin n)) (F : Pairs n) := rank (graphOf F) V

lemma graphOf_edges (G : Graph n) (V : Finset (Fin n)) :
    graphOf (edges G V) = restrict G V := by
  ext i j
  rw [graphOf,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,h | h⟩
    · obtain ⟨h,e⟩ := mem_filter.mp h
      exact ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_product.mp (mem_filter.mp h).1).2,e⟩
    obtain ⟨h,e⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp (mem_filter.mp h).1).2,(mem_product.mp (mem_filter.mp h).1).1,e.symm⟩
  rintro ⟨hi,hj,h⟩
  refine ⟨h.ne,?_⟩
  rcases lt_or_gt_of_ne h.ne with lt | lt
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt⟩,h⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,lt⟩,h.symm⟩)

theorem euclideanRank_edges (G : Graph n) (V : Finset (Fin n)) :
    euclideanRank V (edges G V) = rank G V := by
  unfold euclideanRank
  rw [graphOf_edges]
  have eq : restrict (restrict G V) V = restrict G V := by
    ext i j
    simp [restrict,and_assoc,and_left_comm,and_comm]
  unfold rank
  rw [eq]

def cofactorRow (x : Point 2) : Point 3 := ![x 0 ^ 2,x 0 * x 1,x 1 ^ 2]

def cofactorMatrix (F : Pairs n) (p : Config n 2) :
    Matrix F (Fin n × Fin 3) ℝ := .of fun e t =>
  let i := e.val.1
  let j := e.val.2
  let w := cofactorRow (p i - p j) t.2
  if t.1 = i then w else if t.1 = j then -w else 0

def cofactorRank (F : Pairs n) : ℕ :=
  sSup (Set.range fun p : Config n 2 => (cofactorMatrix F p).rank)

abbrev PairRank (n : ℕ) := Pairs n → ℕ

structure K5Matroid (V : Finset (Fin n)) (r : PairRank n) : Prop where
  bound : ∀ F ⊆ pairs V, r F ≤ F.card
  mono : ∀ F D, F ⊆ D → D ⊆ pairs V → r F ≤ r D
  submod : ∀ F ⊆ pairs V, ∀ D ⊆ pairs V, r (F ∪ D) + r (F ∩ D) ≤ r F + r D
  circuit : ∀ X ⊆ V, X.card = 5 → r (pairs X) + 1 = (pairs X).card ∧
    ∀ F, F ⊂ pairs X → r F = F.card

def GreatestK5 (V : Finset (Fin n)) (r : PairRank n) : Prop :=
  K5Matroid V r ∧ ∀ t, K5Matroid V t → ∀ F ⊆ pairs V, t F ≤ r F

def ProperSequence (V : Finset (Fin n)) (L : Blocks n) : Prop :=
  ∀ A X B, L = A ++ X :: B → X ⊆ V ∧ X.card = 5 ∧ ¬ pairs X ⊆ covered A

def SequenceTest (V : Finset (Fin n)) (F : Pairs n) : Prop :=
  ∀ L, ProperSequence V L → L.length ≤ (covered L \ F).card

def RankClosure (V : Finset (Fin n)) (r : PairRank n) (F : Pairs n) :=
  (pairs V).filter fun e => r (insert e F) = r F

def MaxClique (V : Finset (Fin n)) (F : Pairs n) (X : Finset (Fin n)) : Prop :=
  X ⊆ V ∧ 5 ≤ X.card ∧ pairs X ⊆ F ∧ ∀ Y ⊆ V, X ⊆ Y → pairs Y ⊆ F → Y = X

def FlatFormula (V : Finset (Fin n)) (r : PairRank n) : Prop :=
  ∀ F ⊆ pairs V, RankClosure V r F = F →
    ∃ L : Blocks n, Shell V 2 L ∧ (∀ X, X ∈ L ↔ MaxClique V F X) ∧
      (r F : ℤ) = (F \ covered L).card + value V L

namespace Source
def jt11 : Prop := ∀ {n} (V : Finset (Fin n)), GreatestK5 V (euclideanRank V)
def jt12 : Prop := ∀ {n} (V : Finset (Fin n)) (F : Pairs n), F ⊆ pairs V →
  (euclideanRank V F = F.card ↔ SequenceTest V F)
def cjt45 : Prop := ∀ {n} (V : Finset (Fin n)), GreatestK5 V cofactorRank
def cjt63 : Prop := ∀ {n} (V : Finset (Fin n)), FlatFormula V cofactorRank

/-- Survey Lemma 4.8. -/
def survey48 : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → GGR G V →
    ∀ F L, Shell V 3 L → Covers G V F L → (F.card : ℤ) + value V L = capacity V →
      F = ∅ ∧ L.length = 1
end Source

lemma pairs_mono (h : X ⊆ V) : pairs X ⊆ pairs V :=
  filter_subset_filter _ (product_subset_product h h)

theorem rank_models_agree (jt : Source.jt11) (cjt : Source.cjt45) (sub : F ⊆ pairs V) :
    euclideanRank V F = cofactorRank F :=
  le_antisymm ((cjt V).2 _ (jt V).1 _ sub) ((jt V).2 _ (cjt V).1 _ sub)

theorem flat_transfer (jt : Source.jt11) (cjt : Source.cjt45) (formula : Source.cjt63)
    (V : Finset (Fin n)) : FlatFormula V (euclideanRank V) := by
  intro F sub flat
  have eq : RankClosure V cofactorRank F = RankClosure V (euclideanRank V) F := by
    ext e
    simp only [RankClosure,mem_filter]
    by_cases he : e ∈ pairs V
    · rw [rank_models_agree jt cjt sub,rank_models_agree jt cjt (insert_subset he sub)]
    simp [he]
  rw [rank_models_agree jt cjt sub]
  exact formula V F sub (eq.trans flat)

lemma covered_snoc (A : Blocks n) (X : Finset (Fin n)) :
    covered (A ++ [X]) = covered A ∪ pairs X := by
  ext e
  simp [covered,or_and_right,exists_or,or_comm]

lemma proper_prefix {A B : Blocks n} (h : ProperSequence V (A ++ B)) : ProperSequence V A := by
  rintro L X R rfl
  exact h L X (R ++ B) (by simp)

theorem sequence_bound {r : PairRank n} (m : K5Matroid V r)
    {L : Blocks n} (h : ProperSequence V L) :
    covered L ⊆ pairs V ∧ r (covered L) + L.length ≤ (covered L).card := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [covered,List.toFinset_nil,biUnion_empty,List.length_nil,add_zero]
    exact ⟨empty_subset _,m.bound _ (empty_subset _)⟩
  | append_singleton A X ih =>
    obtain ⟨sub,le⟩ := ih (proper_prefix h)
    obtain ⟨xs,xc,new⟩ := h A X [] rfl
    have less : covered A ∩ pairs X ⊂ pairs X :=
      ⟨inter_subset_right,fun he => new (Subset.trans he inter_subset_left)⟩
    obtain ⟨dep,indep⟩ := m.circuit X xs xc
    have sm := m.submod _ sub _ (pairs_mono xs)
    rw [indep _ less] at sm
    have := card_union_add_card_inter (covered A) (pairs X)
    rw [covered_snoc,List.length_append,List.length_singleton]
    exact ⟨union_subset sub (pairs_mono xs),by omega⟩

theorem sequence_necessary {r : PairRank n} (m : K5Matroid V r)
    (sub : F ⊆ pairs V) (ind : r F = F.card) : SequenceTest V F := by
  intro L h
  obtain ⟨cov,le⟩ := sequence_bound m h
  have sm := m.submod _ cov _ sub
  have mono := m.mono F (covered L ∪ F) subset_union_right (union_subset cov sub)
  have ib : r (covered L ∩ F) = (covered L ∩ F).card := by
    let T := covered L ∩ F
    have ts : T ⊆ F := inter_subset_right
    have ss := m.submod T (Subset.trans ts sub) (F \ T) (Subset.trans sdiff_subset sub)
    rw [union_sdiff_of_subset ts] at ss
    have u := m.bound (F \ T) (Subset.trans sdiff_subset sub)
    have := card_sdiff_add_card_eq_card ts
    exact le_antisymm (m.bound T (Subset.trans ts sub)) (by change T.card ≤ r T; omega)
  have := card_sdiff_add_card_inter (covered L) F
  omega

end Rigidity.E3
