module

public import Rigidity.Euclidean3.Geometry.Motions
public import Rigidity.Euclidean3.Geometry.Bipartite

@[expose] public section

/-! Definitions from §§1, 5–8; reversing a fill; the exact inputs to the peeling argument. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W S : Finset (Fin n)} {v : Fin n} {p q : Config n 3}

def Closed (G : Graph n) (V : Finset (Fin n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ i ∈ V ∧ j ∈ V ∧ rank (addPair G i j) V = rank G V

def CommonFour (G : Graph n) (V W A : Finset (Fin n)) : Prop :=
  A ⊆ V \ W ∧ A.card = 4 ∧ ∀ a ∈ A, ∀ w ∈ W, Closed G V a w

def Bv (G : Graph n) (V : Finset (Fin n)) (v : Fin n) : Prop :=
  (nbr G V v).card = 5 ∧ ∃ A, CommonFour G (V.erase v) (nbr G V v) A

def missing (G : Graph n) (V W : Finset (Fin n)) : Pairs n :=
  (pairs W).filter fun e => ¬ Closed G V e.1 e.2

def changedPairs (W : Finset (Fin n)) (p q : Config n 3) : Pairs n :=
  (pairs W).filter fun e => sq (p e.1) (p e.2) ≠ sq (q e.1) (q e.2)

def Witness (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (p q : Config n 3) : Prop :=
  AlgebraicGeneric p ∧ Equivalent (restrict G V) 2 p q ∧
    (changedPairs (nbr G V v) p q).Nonempty

def DifferencePlane (W : Finset (Fin n)) (p q : Config n 3) : Prop :=
  ∃ (u : Point 3) (c : ℝ), u ≠ 0 ∧ ∀ x : Point 3, (x ⬝ᵥ u = c ↔
    ∃ y : Point 3, ∀ i ∈ W, ∀ j ∈ W,
      sq x (p i) - sq x (p j) = sq y (q i) - sq y (q j))

def Partition (W L R I : Finset (Fin n)) : Prop :=
  W = L ∪ R ∪ I ∧ Disjoint L R ∧ Disjoint L I ∧ Disjoint R I ∧
    2 ≤ L.card ∧ 2 ≤ R.card ∧ I.card ≤ 2

def Split (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (L R I : Finset (Fin n)) : Prop :=
  Partition (nbr G V v) L R I ∧ missing G (V.erase v) (nbr G V v) ⊆ cross L R

def SplitWitness (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (p q : Config n 3) : Prop :=
  ∃ L R I, Split G V v L R I ∧ changedPairs (nbr G V v) p q = cross L R

def SpecialCover (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (A : Finset (Fin n))
    (L : Blocks n) : Prop :=
  let U := V.erase v
  let W := nbr G V v
  A ⊆ U \ W ∧ A.card = 4 ∧ Shell U 2 L ∧
    (∀ X ∈ L, (X ∩ A).card ≤ 1 ∧ (X ∩ W).card ≤ 1) ∧
    edges G U ⊆ cross A W ∪ covered L ∧
    20 + value U L - ((covered L ∩ cross A W).card : ℤ) = capacity U - 1

def OneStep (G : Graph n) (V : Finset (Fin n)) (v : Fin n) : Prop :=
  Step G V v ∧ freedom G V v = 1

namespace Statement

/-- Theorem 3 including the no-partition corollary. -/
def dichotomy : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, OneStep G V v →
    (∀ p q, Witness G V v p q → SplitWitness G V v p q ∨ Bv G V v) ∧
    (Bv G V v → missing G (V.erase v) (nbr G V v) = pairs (nbr G V v) ∧ ¬ GGR G V) ∧
    ((¬ ∃ L R I, Split G V v L R I) →
      (GGR G V ↔ ¬ Bv G V v ∧ GGR (fill G {v}) (V.erase v)))

/-- Theorem 4, with the generic homogeneous coordinates quantified separately. -/
def affineFive : Prop :=
  ∀ {n} (G : Graph n) (p : Config n 4), AlgebraicGeneric p →
    ∀ S : Finset (Fin n), S.card = 5 →
    (AffineNontrivial {q | Motion G p q} S p ↔
      (∃ D, CommonFour G univ S D) ∧ (missing G univ S).Nonempty) ∧
    (AffineNontrivial {q | Motion G p q} S p →
      OneDimOn {q | Motion G p q} S p ∧ missing G univ S = pairs S)

/-- Theorem 11. -/
def special : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, v ∈ V → Conn G V 4 → RR G V →
    (nbr G V v).card = 5 →
    ((freedom G V v = 1 ∧ Bv G V v) ↔ ∃ A L, SpecialCover G V v A L) ∧
    ((freedom G V v = 1 ∧ Bv G V v) → ¬ GGR G V ∧ ∃! A, CommonFour G (V.erase v) (nbr G V v) A)

/-- Theorem 13. -/
def collapse : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, OneStep G V v → Bv G V v →
    GGR (fill G {v}) (V.erase v) → K55 G V

/-- Theorem 14. -/
def mirrorExclusion : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, OneStep G V v →
    ∀ p q, Witness G V v p q → DifferencePlane (nbr G V v) p q →
    ¬ GGR (fill G {v}) (V.erase v)

end Statement

theorem restore (hc : Conn G V 4) (hv : v ∈ V) (hg : GGR (fill G {v}) (V.erase v))
    (stable : ∀ p q, ¬ Witness G V v p q) : GGR G V := by
  intro p hp q he
  have fixed : ∀ i ∈ nbr G V v, ∀ j ∈ nbr G V v, i < j →
      sq (p i) (p j) = sq (q i) (q j) := by
    intro i hi j hj lt
    by_contra ne
    exact stable p q ⟨hp,he,(i,j),
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt⟩,ne⟩⟩
  have ef : Equivalent (restrict (fill G {v}) (V.erase v)) 2 p q := by
    rintro i j ⟨hi,hj,ne,path⟩
    have mi := (mem_erase.mp hi).2
    have mj := (mem_erase.mp hj).2
    rcases via_single path with eq | adj | ⟨iv,vj⟩
    · contradiction
    · exact he i j ⟨mi,mj,adj⟩
    have a : i ∈ nbr G V v := mem_filter.mpr ⟨mi,iv.symm⟩
    have b : j ∈ nbr G V v := mem_filter.mpr ⟨mj,vj⟩
    rcases lt_or_gt_of_ne ne with l | l
    · exact fixed _ a _ b l
    exact (sq_symm _ _).trans ((fixed _ b _ a l).trans (sq_symm _ _))
  obtain ⟨T,ht,_,fit⟩ := align (V.erase v) q p (fun i hi j hj => (hg p hp q ef i hi j hj).symm)
  have all (i) (hi : i ∈ V) : T (q i) = p i := by
    by_cases eq : i = v
    · subst i
      apply anchors hp (hc.degree hv)
      intro j hj
      have x := mem_filter.mp hj
      rw [← fit j (nbr_subset hj),ht,fit j (nbr_subset hj)]
      exact (he v j ⟨hv,x.1,x.2⟩).symm
    exact fit _ (mem_erase.mpr ⟨eq,hi⟩)
  intro i hi j hj
  rw [← all i hi,← all j hj]
  exact ht _ _

/-- The two geometric outputs of the distance-difference argument in §5.
The plane conclusion is retained, since the weaker printed disjunction alone
does not imply the peeling theorem. -/
def DistanceBranches : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, Step G V v →
    ∀ p q, Witness G V v p q → freedom G V v = 1 ∧
      ((DifferencePlane (nbr G V v) p q ∧ SplitWitness G V v p q) ∨ Bv G V v)

theorem peel_of_branches (k : Source.k55) (branch : DistanceBranches)
    (collapse : Statement.collapse) (mirror : Statement.mirrorExclusion) :
    Statement.elimination := by
  intro n G V v h
  constructor
  · intro hg
    exact ⟨fun bad => k _ _ bad hg,hg.fill_vertex h.1⟩
  rintro ⟨notK,filled⟩
  refine restore h.2.1 h.1 filled ?_
  intro p q w
  obtain ⟨one,plane | b⟩ := branch _ _ _ h p q w
  · exact mirror _ _ _ ⟨h,one⟩ p q w plane.1 filled
  exact notK (collapse _ _ _ ⟨h,one⟩ b filled)

theorem dichotomy_of_branches (branch : DistanceBranches)
    (bcase : ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, OneStep G V v → Bv G V v →
      missing G (V.erase v) (nbr G V v) = pairs (nbr G V v) ∧ ¬ GGR G V) :
    Statement.dichotomy := by
  intro n G V v h
  have cases' (p q) (w : Witness G V v p q) : SplitWitness G V v p q ∨ Bv G V v :=
    (branch G V v h.1 p q w).2.imp_left And.right
  refine ⟨cases',bcase G V v h,fun ns => ⟨fun hg =>
    ⟨fun b => (bcase G V v h b).2 hg,hg.fill_vertex h.1.1⟩,?_⟩⟩
  rintro ⟨nb,fill⟩
  refine restore h.1.2.1 h.1.1 fill ?_
  intro p q w
  obtain ⟨l,r,i,sp,_⟩ := (cases' p q w).resolve_right nb
  exact ns ⟨l,r,i,sp⟩

end Rigidity.E3
