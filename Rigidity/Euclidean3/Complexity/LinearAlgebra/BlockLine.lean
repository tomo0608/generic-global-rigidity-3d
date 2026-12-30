import Rigidity.Euclidean3.Geometry.Deform
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

open Gale Polynomial

lemma polynomial_rank {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ P) (b : ℝ) :
    ∀ᶠ s : ℝ in cofinite, (A.map (ev b)).rank ≤ (A.map (ev s)).rank := by
  obtain ⟨α,a,inj,sp,ind⟩ := exists_linearIndependent' ℝ (A.map (ev b)).col
  letI : Fintype α := Fintype.ofInjective a inj
  let B := A.submatrix id a
  have comm (s) : ev s (Bᵀ * B).det =
      (((A.map (ev s)).submatrix id a)ᵀ * (A.map (ev s)).submatrix id a).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map]
    rfl
  have nz : (Bᵀ * B).det ≠ 0 := by
    have h : ev b (Bᵀ * B).det ≠ 0 := by
      rw [comm]
      exact (Four.gram_inj _).mpr (Matrix.mulVec_injective_iff.mpr ind)
    exact fun e => h (by rw [e,map_zero])
  have g : ∀ᶠ s : ℝ in cofinite, ev s (Bᵀ * B).det ≠ 0 := by
    rw [eventually_cofinite]
    simpa only [ne_eq,not_not] using finite_setOf_isRoot nz
  filter_upwards [g] with s hs
  rw [comm] at hs
  have li : LinearIndependent ℝ ((A.map (ev s)).col ∘ a) :=
    Matrix.mulVec_injective_iff.mp ((Four.gram_inj _).mp hs)
  rw [Matrix.rank_eq_finrank_span_cols,← sp,finrank_span_eq_card ind,← finrank_span_eq_card li,
    Matrix.rank_eq_finrank_span_cols]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

def line {E : Type} [AddCommGroup E] [Module ℝ E] (A B : E) (s : ℝ) : E :=
  (1 - s) • A + s • B

@[simp] lemma line_zero {E : Type} [AddCommGroup E] [Module ℝ E] (A B : E) :
    line A B 0 = A := by simp [line]

@[simp] lemma line_one {E : Type} [AddCommGroup E] [Module ℝ E] (A B : E) :
    line A B 1 = B := by simp [line]

lemma line_rank {E H : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] (A B : E →ₗ[ℝ] H) (b : ℝ) :
    ∀ᶠ s : ℝ in cofinite, finrank ℝ (LinearMap.range (line A B b)) ≤
      finrank ℝ (LinearMap.range (line A B s)) := by
  let e := finBasis ℝ E
  let h := finBasis ℝ H
  let M := LinearMap.toMatrix e h
  let T := Matrix.of fun i j => (1-X) * C (M A i j) + X * C (M B i j)
  have eq (s) : (T.map (ev s)).rank = finrank ℝ (LinearMap.range (line A B s)) := by
    have q : T.map (ev s) = M (line A B s) := by
      ext i j
      simp [T,line]
      exact mul_comm _ _
    rw [q,Matrix.rank_eq_finrank_range_toLin _ h e,Matrix.toLin_toMatrix]
  simpa only [eq] using polynomial_rank T b

end Rigidity.E3.Block
