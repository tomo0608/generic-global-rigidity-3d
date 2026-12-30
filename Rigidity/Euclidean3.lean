import Rigidity.Euclidean3.Complexity.Quadratic
import Rigidity.Euclidean3.Complexity.Pencils.PolyHitScore
import Rigidity.Euclidean3.Complexity.Pencils.PolyPowerReduction
import Rigidity.Euclidean3.Complexity.Matrices.PolyWordMatrix
import Rigidity.Euclidean3.Complexity.Tensors.PolyRoundTriple
import Rigidity.Euclidean3.Complexity.Matrices.PolyInverse
import Rigidity.Euclidean3.Complexity.Matrices.PolyPivot
import Rigidity.Euclidean3.Complexity.Tensors.PolyRoundBlock
import Rigidity.Euclidean3.Complexity.Tensors.PolyTensor
import Rigidity.Euclidean3.Complexity.Tensors.PolyDims
import Rigidity.Euclidean3.Complexity.Tensors.PolySelect
import Rigidity.Euclidean3.Complexity.Pencils.PolyRank
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCAlgorithm
import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRat
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRankLoop
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPivotSearch
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordCoeff
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCLinearize
import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinary
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCImprove
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCommonGreedy
import Rigidity.Euclidean3.Complexity.LinearAlgebra.DBTReduction
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCBounded
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCInteger
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSimultaneous
import Rigidity.Euclidean3.Complexity.Programs.PolyWords
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRound
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCompress
import Rigidity.Euclidean3.Complexity.Programs.PolyIterate
import Rigidity.Euclidean3.Complexity.Programs.Poly
import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockTensor
import Rigidity.Euclidean3.Complexity.MachineCleanup
import Rigidity.Euclidean3.LocalRigidity.Cofactor.Cofactor
import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorCompare
import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorRadial
import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorSaturate
import Rigidity.Euclidean3.Complexity.Machine
import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockPencil
import Rigidity.Euclidean3.Complexity.LinearAlgebra.IntegerGrid
import Rigidity.Euclidean3.Mirror.MirrorDerivative
import Rigidity.Euclidean3.Elimination.FreedomCounts
import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockScalar
import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorFinal
import Rigidity.Euclidean3.FivePoints.FiveProof
import Rigidity.Euclidean3.LocalRigidity.BadMotions.Bad
import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorDebt
import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorPattern
import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMatroid
import Rigidity.Euclidean3.Complexity.RankQueries
import Rigidity.Euclidean3.Cancellation.SignedPolynomial
import Rigidity.Euclidean3.Complexity.LinearAlgebra.Cyclic
import Rigidity.Euclidean3.Cancellation.SignedBasis
import Rigidity.Euclidean3.Elimination.SmallGlobal
import Rigidity.Euclidean3.Stress.StressNecessity
import Rigidity.Euclidean3.Mirror.Mirror
import Rigidity.Euclidean3.FivePoints.FiveProofJets
import Rigidity.Euclidean3.Stress.CGT
import Rigidity.Euclidean3.Covers.Flat
import Rigidity.Euclidean3.Covers.Collapse
import Rigidity.Euclidean3.Covers.CoverLift
import Rigidity.Euclidean3.Covers.Special
import Rigidity.Euclidean3.Elimination.StarStress
import Rigidity.Euclidean3.Elimination.PlaneBranch
import Rigidity.Euclidean3.Elimination.RigidDeletion
import Rigidity.Euclidean3.Elimination.Freedom
import Rigidity.Euclidean3.Stress.K55
import Rigidity.Euclidean3.LocalRigidity.JT42
import Rigidity.Euclidean3.LocalRigidity.Rigidity
import Rigidity.Euclidean3.Elimination.Branches
import Rigidity.Euclidean3.Complexity.Complexity
import Rigidity.Euclidean3.LocalRigidity.RankTransfer
import Rigidity.Euclidean3.Elimination.Sequence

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
      rw [torsoCriterion G univ (by simpa using Nat.lt_of_not_ge h)]
      simp [TorsoCondition,AllTorsos]

/-- Theorem 19 with the exceptional graph and small cases included. -/
theorem global_iff_cover {n : ℕ} (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      if n ≤ 4 then Clique G univ else ¬ K55 G univ ∧ CoverTest G univ := by
  rw [← ggr_univ]
  split
  · exact small_global (by simpa)
  · next h =>
      have size : 5 ≤ (univ : Finset (Fin n)).card := by simpa using Nat.lt_of_not_ge h
      constructor
      · intro hg
        have ne := ((torsoCriterion G _ size).mp hg).2.1
        exact ⟨ne,(coverCriterion G _ size ne).mp hg⟩
      · exact fun ⟨ne,cov⟩ => (coverCriterion G _ size ne).mpr cov

theorem signed_obstruction {n} {G : Graph n} {V W : Finset (Fin n)} {B : Pairs n}
    (big : 5 ≤ V.card) (rr : RR G V) (sub : W ⊆ V) (size : W.card = 4)
    (b : Signed.Basis G V B) :
    Signed.Cancel G V B (V \ W) ↔ K55 G V ∨ TightObstruction G V :=
  Signed.signed_obstruction coverCriterion big rr sub size b

theorem rank_queries {n} (G : Graph n) :
    ((Queries.solve (n+1) G univ).run Queries.oracle = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    ∀ r, (Queries.solve (n+1) G univ).calls r ≤ (n+1) * (1 + (n*n+n)) :=
  ⟨(Queries.correct elimination _ (by simp)).trans (ggr_univ G),fun r => Queries.bound r _ _ _⟩

/-- Section 10 with the recursive tensor-rank routine answering every
request. This is a correctness and call-count theorem. -/
def localRankAlgorithm {n} (G : Graph n) : ℕ := (PC.graphSystem G).algorithm.1

def globalAlgorithm {n} (G : Graph n) : Bool :=
  (Queries.solve (n+1) G univ).run localRankAlgorithm

theorem global_algorithm {n} (G : Graph n) :
    (globalAlgorithm G = true ↔ ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    (Queries.solve (n+1) G univ).calls localRankAlgorithm ≤ (n+1) * (1 + (n*n+n)) := by
  have eq : (localRankAlgorithm : Graph n → ℕ) = Queries.oracle :=
    funext fun H => PC.graph_algorithm H
  exact ⟨by rw [globalAlgorithm,eq]; exact (rank_queries G).1,
    (rank_queries G).2 localRankAlgorithm⟩

/-- The optimized decision tree, including its cost on every oracle path. -/
theorem quadratic_queries {n} (G : Graph n) :
    ((Queries.Fast.solve G).run Queries.oracle = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    ∀ r, (Queries.Fast.solve G).calls r ≤ 1 + n*(n-1)/2 + n*(n+6) :=
  ⟨(Queries.Fast.correct elimination G).trans (ggr_univ G), Queries.Fast.bound G⟩

theorem quadratic_algorithm {n} (G : Graph n) :
    ((Queries.Fast.solve G).run localRankAlgorithm = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    (Queries.Fast.solve G).calls localRankAlgorithm ≤ 1 + n*(n-1)/2 + n*(n+6) := by
  have eq : (localRankAlgorithm : Graph n → ℕ) = Queries.oracle :=
    funext fun H => PC.graph_algorithm H
  rw [eq]
  exact ⟨(quadratic_queries G).1,(quadratic_queries G).2 _⟩

end Rigidity.E3
