module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.Cyclic
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMatroid

@[expose] public section

/-! Transfer of maximality and the flat formula from the Euclidean
rank to the planar cofactor representation on its actual ground set. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Cofactor

def EqualRanks : Prop :=
  ∀ {n : ℕ} (V : Finset (Fin n)) (F : Pairs n), F ⊆ pairs V →
    euclideanRank V F = cofactorRank F

theorem cjt45_of_equal (jt : Source.jt44) (h : EqualRanks) : Source.cjt45 := by
  intro n V
  refine ⟨cofactor_matroid V,fun r hr F fs => ?_⟩
  rw [← h V F fs]
  exact (jt11_of_sequence (jt12_iff.mp (jt12_of_jt44 jt)) V).2 r hr F fs

theorem cjt63_of_equal (jt : Source.jt44) (h : EqualRanks) : Source.cjt63 := by
  intro n V F sub flat
  have eq : RankClosure V (euclideanRank V) F = RankClosure V cofactorRank F := by
    ext e
    simp only [RankClosure,mem_filter]
    by_cases he : e ∈ pairs V
    · rw [h V F sub,h V _ (insert_subset he sub)]
    simp [he]
  rw [← h V F sub]
  exact jt12_iff_flats.mp (jt12_of_jt44 jt) V F sub (eq.trans flat)

end Rigidity.E3.Cofactor
