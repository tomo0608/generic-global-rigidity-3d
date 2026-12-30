import Rigidity.StarSpan
open Matrix Module
noncomputable section
namespace Rigidity.Star
variable {R : Type} [Field R]

def sample (g : Kept → Direction R) : Matrix Kept Kept R :=
  Matrix.of fun i j => vector (g j) i.val

def member (g : Direction R) : space R :=
  ⟨vector g,Submodule.subset_span (Set.mem_range_self g)⟩

theorem reconstruct {g : Kept → Direction R} (h : (sample g).det ≠ 0)
    (v : space R) : ∃ c : Kept → R, ∑ j, c j • member (g j) = v := by
  have sur := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((sample g).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨c,hc⟩ := sur (compress R v)
  refine ⟨c,compress_injective ?_⟩
  rw [map_sum,← hc]
  funext i
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem transfer {g : Kept → Direction R} (h : (sample g).det ≠ 0)
    (L : (Index → R) →ₗ[R] R) {b : Direction R} (hb : L (vector b) ≠ 0) :
    ∃ j, L (vector (g j)) ≠ 0 := by
  obtain ⟨c,hc⟩ := reconstruct h (member b)
  by_contra! hz
  let f := L.comp (space R).subtype
  apply hb
  change f (member b) = 0
  rw [← hc,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,show f (member (g j)) = 0 from hz j,smul_zero]

theorem sharp {g : Kept → Direction R} (h : (sample g).det ≠ 0) :
    finrank R (space R) = 51 := by
  have sur := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((sample g).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
  have hs : Function.Surjective (compress R) := by
    intro b
    obtain ⟨c,hc⟩ := sur b
    refine ⟨∑ j, c j • member (g j),?_⟩
    rw [map_sum,← hc]
    funext i
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have dim := (LinearEquiv.ofBijective (compress R) ⟨compress_injective,hs⟩).finrank_eq
  rwa [finrank_pi,kept_card] at dim
end Rigidity.Star
