module

public import Rigidity.Euclidean3.Complexity.Quadratic

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.Cofactor
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorCompare
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorRadial
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorSaturate
public import Rigidity.Euclidean3.Mirror.MirrorDerivative
public import Rigidity.Euclidean3.Elimination.FreedomCounts
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorFinal
public import Rigidity.Euclidean3.FivePoints.FiveProof
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.Bad
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorDebt
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorPattern
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMatroid
public import Rigidity.Euclidean3.Complexity.LinearAlgebra.Cyclic
public import Rigidity.Euclidean3.Elimination.SmallGlobal
public import Rigidity.Euclidean3.Stress.StressNecessity
public import Rigidity.Euclidean3.Mirror.Mirror
public import Rigidity.Euclidean3.FivePoints.FiveProofJets
public import Rigidity.Euclidean3.Stress.CGT
public import Rigidity.Euclidean3.Covers.Flat
public import Rigidity.Euclidean3.Covers.Collapse
public import Rigidity.Euclidean3.Covers.CoverLift
public import Rigidity.Euclidean3.Covers.Special
public import Rigidity.Euclidean3.Elimination.StarStress
public import Rigidity.Euclidean3.Elimination.PlaneBranch
public import Rigidity.Euclidean3.Elimination.RigidDeletion
public import Rigidity.Euclidean3.Elimination.Freedom
public import Rigidity.Euclidean3.Stress.K55
public import Rigidity.Euclidean3.LocalRigidity.JT42
public import Rigidity.Euclidean3.LocalRigidity.Rigidity
public import Rigidity.Euclidean3.Elimination.Branches
public import Rigidity.Euclidean3.LocalRigidity.RankTransfer
public import Rigidity.Euclidean3.Elimination.Sequence

@[expose] public section

/-! Entry point for the Euclidean 3D project. The final statements below assemble
the geometric proofs without external theorem hypotheses. -/
noncomputable section
open Finset
namespace Rigidity.E3

theorem hendrickson_of_cgt (cgt : Source.cgt210) : Source.hendrickson :=
  hendrickson cgt (ghtRank_of_cgt cgt)

theorem survey48_from_stresses (cgt : Source.cgt210) : Source.survey48 :=
  survey48 (hendrickson_of_cgt cgt)

theorem cgt210 : Source.cgt210 := cgt_of_necessity GHT.necessity
theorem ghtRank : Source.ghtRank := ghtRank_of_cgt cgt210
theorem ght44 : Source.ght44 := ght44_of_cgt cgt210
theorem hendrickson3 : Source.hendrickson := hendrickson_of_cgt cgt210
theorem survey48_unconditional : Source.survey48 := survey48 hendrickson3

theorem jt44 : Source.jt44 := Bad.jt44
theorem jt12 : Source.jt12 := jt12_of_jt44 jt44
theorem jt11 : Source.jt11 := jt11_of_sequence (jt12_iff.mp jt12)
theorem flats {n} (V : Finset (Fin n)) : FlatFormula V (euclideanRank V) :=
  jt12_iff_flats.mp jt12 V
theorem special : Statement.special := special_of_flats flats cgt210
theorem collapse : Statement.collapse := collapse_of_flats flats ght44
theorem mirrorExclusion : Statement.mirrorExclusion := mirror_exclusion cgt210 jt44
theorem cofactor_le {n} {V : Finset (Fin n)} {F : Pairs n} (sub : F ⊆ pairs V) :
    cofactorRank F ≤ euclideanRank V F := (jt11 V).2 _ (cofactor_matroid V) _ sub

theorem cjt45 : Source.cjt45 := cjt45_of_jt44 jt44
theorem cjt63 : Source.cjt63 := cjt63_of_jt44 jt44
theorem cofactor_eq {n} {V : Finset (Fin n)} {F : Pairs n} (sub : F ⊆ pairs V) :
    euclideanRank V F = cofactorRank F := Cofactor.equal_ranks jt44 V F sub

theorem torso_from_stresses (cgt : Source.cgt210)
    (five : FiveForward) (collapse : Statement.collapse)
    (mirror : Statement.mirrorExclusion) :
    Statement.torsoCriterion :=
  torso_reduction (necessity_of_sources (hendrickson_of_cgt cgt) k55)
    (peel_of_branches k55 (distance_of_five (affineFive_iff.mpr five)) collapse mirror) freedomSum

theorem main_of_flats (cgt : Source.cgt210)
    (flat : ∀ {n} (U : Finset (Fin n)), FlatFormula U (euclideanRank U))
    (five : FiveForward) (mirror : Statement.mirrorExclusion) :
    Statement.torsoCriterion ∧ Statement.elimination ∧ Statement.dichotomy ∧
    Statement.affineFive ∧ Statement.special ∧ Statement.collapse ∧
    Statement.fiveConnected ∧ Statement.coverCriterion := by
  have coll : Statement.collapse := collapse_of_flats flat (ght44_of_cgt cgt)
  have tor : Statement.torsoCriterion := torso_from_stresses cgt five coll mirror
  exact ⟨tor,peel_of_branches k55 (distance_of_five (affineFive_iff.mpr five)) coll mirror,
    dichotomy_of_forward cgt five,affineFive_iff.mpr five,special_of_flats flat cgt,
    coll,five_of_flats flat tor,cover_of_flats flat tor⟩

theorem main_of_sequence (jt : Source.jt12) (star : Source.jt44) (five : FiveForward) :
    Statement.torsoCriterion ∧ Statement.elimination ∧ Statement.dichotomy ∧
    Statement.affineFive ∧ Statement.special ∧ Statement.collapse ∧
    Statement.fiveConnected ∧ Statement.coverCriterion :=
  main_of_flats cgt210 (jt12_iff_flats.mp jt) five (mirror_exclusion cgt210 star)

theorem main_of_star (star : Source.jt44) (five : FiveForward) :
    Statement.torsoCriterion ∧ Statement.elimination ∧ Statement.dichotomy ∧
    Statement.affineFive ∧ Statement.special ∧ Statement.collapse ∧
    Statement.fiveConnected ∧ Statement.coverCriterion :=
  main_of_sequence (jt12_of_jt44 star) star five

theorem five_from_cover
    (criterion : Statement.coverCriterion) : Statement.fiveConnected :=
  five_of_cover local_cover_bound (necessity_of_sources (hendrickson3) k55) criterion

theorem necessary_cover_and_torsos
    {n} {G : Graph n} {V : Finset (Fin n)} (size : 5 ≤ V.card) (hg : GGR G V) :
    CoverTest G V ∧ TorsoCondition G V :=
  ⟨cover_necessary (hendrickson3) local_cover_bound size hg,
    torso_necessary (necessity_of_sources (hendrickson3) k55) size hg⟩


/-! Statements of the manuscript, with every geometric input discharged. -/

theorem affineFive : Statement.affineFive := FiveProof.affineFive
theorem dichotomy : Statement.dichotomy := dichotomy_of_forward cgt210 FiveProof.forward
theorem elimination : Statement.elimination :=
  peel_of_branches k55 (distance_of_five affineFive) collapse mirrorExclusion
theorem torsoCriterion : Statement.torsoCriterion :=
  torso_reduction (necessity_of_sources hendrickson3 k55) elimination freedomSum
theorem fiveConnected : Statement.fiveConnected := five_of_flats flats torsoCriterion
theorem coverCriterion : Statement.coverCriterion := cover_of_flats flats torsoCriterion

/-- Theorem 1 on the whole graph, including graphs with at most four vertices. -/
theorem global_iff_torsos {n : ℕ} (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      if n ≤ 4 then Clique G univ else
        Conn G univ 4 ∧ ¬ K55 G univ ∧
        ∀ B : Finset (Fin n), 5 ≤ B.card → RR (torso G univ B) B := by
  rw [← ggr_univ]
  split
  · exact small_global (by simpa)
  · next h =>
      rw [torsoCriterion G univ (by simpa using! Nat.lt_of_not_ge h)]
      simp [TorsoCondition,AllTorsos]

/-- Theorem 19 with the exceptional graph and small cases included. -/
theorem global_iff_cover {n : ℕ} (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      if n ≤ 4 then Clique G univ else ¬ K55 G univ ∧ CoverTest G univ := by
  rw [← ggr_univ]
  split
  · exact small_global (by simpa)
  · next h =>
      have size : 5 ≤ (univ : Finset (Fin n)).card := by simpa using! Nat.lt_of_not_ge h
      constructor
      · intro hg
        have ne := ((torsoCriterion G _ size).mp hg).2.1
        exact ⟨ne,(coverCriterion G _ size ne).mp hg⟩
      · exact fun ⟨ne,cov⟩ => (coverCriterion G _ size ne).mpr cov

theorem quadratic_queries {n} (G : Graph n) :
    ((Queries.Fast.solve G).run Queries.oracle = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    ∀ r, (Queries.Fast.solve G).calls r ≤ 1 + n*(n-1)/2 + n*(n+6) :=
  ⟨(Queries.Fast.correct elimination G).trans (ggr_univ G), Queries.Fast.bound G⟩

end Rigidity.E3
