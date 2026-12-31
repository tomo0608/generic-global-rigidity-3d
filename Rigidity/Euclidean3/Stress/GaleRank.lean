module

public import Rigidity.Euclidean3.Stress.PositivePath

@[expose] public section

/-! Choice of a positive parameter preserving rank and normalized
genericity. Only one real parameter is needed. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.Gale
variable {n : ℕ} {p : Config n 3} {M : StressMatrix n}

lemma keep_rank (A : Matrix (Fin n) (Fin n) P) (init : A.map (ev 0) = M) :
    ∃ Q : P, ev 0 Q ≠ 0 ∧ ∀ t : ℝ, ev t Q ≠ 0 → M.rank ≤ (A.map (ev t)).rank := by
  obtain ⟨κ,a,inj,sp,ind⟩ := exists_linearIndependent' ℝ M.col
  letI : Fintype κ := Fintype.ofInjective a inj
  let B := A.submatrix id a
  have comm (t) : ev t (Bᵀ * B).det =
      (((A.map (ev t)).submatrix id a)ᵀ * (A.map (ev t)).submatrix id a).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map]
    rfl
  refine ⟨(Bᵀ * B).det,?_,fun t nz => ?_⟩
  · rw [comm,init]
    exact (Four.gram_inj _).mpr (Matrix.mulVec_injective_iff.mpr ind)
  rw [comm] at nz
  have li : LinearIndependent ℝ ((A.map (ev t)).col ∘ a) :=
    Matrix.mulVec_injective_iff.mp ((Four.gram_inj _).mp nz)
  rw [← Matrix.finrank_span_range_col,← sp,finrank_span_eq_card ind,← finrank_span_eq_card li,
    ← Matrix.finrank_span_range_col]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

lemma choose_parameter (hp : AlgebraicGeneric p) (Y : Fin n → Fin 4 → P)
    (y0 : specialize Y 0 = homogenize p 1) (A : Matrix (Fin n) (Fin n) P)
    (init : A.map (ev 0) = M) :
    ∃ (t : ℝ) (q : Config n 3) (b : Fin n → ℝ), 1 < t ∧ AlgebraicGeneric q ∧
      specialize Y t = homogenize q b ∧ M.rank ≤ (A.map (ev t)).rank := by
  obtain ⟨a,hy,nz⟩ := generic_scale hp
  let W : Fin n → Fin 4 → P := fun i k => C (a i) * Y i k
  have scale (t : ℝ) (i) : specialize W t i = a i • specialize Y t i := by
    funext j
    simp [specialize,W]
  have h : specialize W 0 = homogenize p a := by
    funext i
    rw [scale,y0]
    change a i • ((1:ℝ) • (Fin.cons 1 (p i) : Point 4)) = _
    rw [one_smul]
    rfl
  obtain ⟨Q,ne,good⟩ := keep_rank A init
  obtain ⟨t,gt,k,g⟩ := generic_parameter (h.symm ▸ hy : AlgebraicGeneric (specialize W 0)) Q ne
  obtain ⟨q,b,hq,_,e⟩ := normalized_generic g
  refine ⟨t,q,fun i => b i / a i,gt,hq,?_,good t k⟩
  funext i
  have l := (scale t i).symm.trans (congrFun e i)
  apply smul_right_injective (M := Point 4) (nz i)
  dsimp only
  rw [l]
  change b i • (Fin.cons 1 (q i) : Point 4) =
    a i • ((b i / a i) • (Fin.cons 1 (q i) : Point 4))
  rw [smul_smul,mul_div_cancel₀ _ (nz i)]

end Rigidity.E3.Gale
