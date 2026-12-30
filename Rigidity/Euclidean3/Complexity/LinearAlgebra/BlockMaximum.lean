import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockRotation
import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockCommute
import Rigidity.Euclidean3.LocalRigidity.BadMotions.Bad
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

variable {A : Data n t} {p : Config n 3}

lemma scalar_compatible (t : ℕ) (p : Config n 3) : Compatible (scalar t p) := by
  intro i j k l _
  change (p i k • (1 : Module.End ℝ (Vec t))) * (p j l • (1 : Module.End ℝ (Vec t))) =
    (p j l • (1 : Module.End ℝ (Vec t))) * (p i k • (1 : Module.End ℝ (Vec t)))
  simp only [smul_mul_assoc,mul_smul_comm,mul_one,smul_smul,mul_comm]

lemma line_lower (A : Data n t) (p : Config n 3) :
    ∀ᶠ s : ℝ in cofinite, ∀ D : Pairs n, dim (scalar t p) D ≤ dim (line (scalar t p) A s) D := by
  rw [Filter.eventually_all]
  intro D
  simpa only [line_zero] using dim_line (scalar t p) A D 0

lemma dim_upper_of_drop (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V)
    (drop : ∀ X : Finset (Fin n), X.card = 5 →
      ∀ᶠ s : ℝ in cofinite, dim (line (scalar t p) A s) (pairs X) + t ≤ t * (pairs X).card) :
    dim A F ≤ t * euclideanRank V F := by
  have small : ∀ᶠ s : ℝ in cofinite, ∀ X : Finset (Fin n), X.card = 5 →
      dim (line (scalar t p) A s) (pairs X) + t ≤ t * (pairs X).card := by
    rw [Filter.eventually_all]
    intro X
    by_cases h : X.card = 5
    · exact (drop X h).mono fun _ g _ => g
    exact Eventually.of_forall fun _ g => (h g).elim
  have hi : ∀ᶠ s : ℝ in cofinite, dim A F ≤ dim (line (scalar t p) A s) F := by
    simpa only [line_one] using dim_line (scalar t p) A F 1
  obtain ⟨s,⟨hs,lo⟩,le⟩ := ((small.and (line_lower A p)).and hi).exists
  have scaled : Scaled V (dim (line (scalar t p) A s)) t := by
    refine ⟨fun D _ => dim_bound _ D,fun _ _ sub _ => dim_mono _ sub,
      fun D _ E _ => dim_submod _ D E,?_⟩
    intro X sub sz
    refine ⟨hs X sz,fun D d => ?_⟩
    have g := lo D
    rw [scalar_dim t hp (Subset.trans d.1 (pairs_mono sub)),
      ((euclidean_matroid V).circuit X sub sz).2 D d] at g
    exact g
  exact le.trans (scaled.upper (jt12_iff_flats.mp (jt12_of_jt44 Bad.jt44) V) fs)


/-- The finite matrix-substitution bound. This holds even for commuting
coordinate classes without requiring an explicit tensor decomposition. -/
theorem upper (h : Compatible A) (fs : F ⊆ pairs V) :
    dim A F ≤ t * euclideanRank V F := by
  obtain ⟨q,hq⟩ := generic_exists n
  exact dim_upper_of_drop hq fs (five_drop h hq)

/-- There is equality at every block size, including size one. -/
theorem maximum (t : ℕ) (fs : F ⊆ pairs V) :
    IsGreatest {d | ∃ A : Data n t, Compatible A ∧ dim A F = d}
      (t * euclideanRank V F) := by
  obtain ⟨q,hq⟩ := generic_exists n
  refine ⟨⟨scalar t q,scalar_compatible _ _,scalar_dim _ hq fs⟩,?_⟩
  rintro _ ⟨A,h,rfl⟩
  exact upper h fs

end Rigidity.E3.Block
