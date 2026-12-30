import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSchurMoments

/-! A finite rank test for the rational block pencil, with an integer
parameter bounded by the number of its columns. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.PC
namespace Schur

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι]
  (L : Matrix ι ι ℚ) (A : Matrix ι κ ℚ) (B : Matrix μ ι ℚ) (D : Matrix μ κ ℚ)

private lemma scalar_map {m n K : Type} [Field K] (f : P →+* K) (c : P) (Y : Matrix m n P) :
    (c • Y).map f = f c • Y.map f := by
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

lemma block_rank_map [Fintype κ] {K : Type} [Field K] (f : P →+* K) (hf : Function.Injective f) (T : Matrix ι ι P) (U : Matrix ι κ P)
    (V : Matrix μ ι P) (Y : Matrix μ κ P) (nz : T.det ≠ 0) :
    Fintype.card ι < ((fromBlocks T U V Y).map f).rank ↔
      T.det • Y ≠ V * T.adjugate * U := by
  have adj : T.adjugate.map f = (T.map f).adjugate :=
    RingHom.map_adjugate f T
  have det : (T.map f).det = f T.det := (RingHom.map_det f T).symm
  have hp : (T.map f).det ≠ 0 := by
    rw [det]
    exact fun h => nz (hf (h.trans (map_zero f).symm))
  have map : (fromBlocks T U V Y).map f =
      fromBlocks (T.map f) (U.map f) (V.map f) (Y.map f) := by
    ext i j; cases i <;> cases j <;> rfl
  have inj : Function.Injective (fun M : Matrix μ κ P => M.map f) :=
    Matrix.map_injective hf
  rw [map,block_rank _ _ _ _ hp,det,← scalar_map,← adj,← Matrix.map_mul,← Matrix.map_mul]
  exact not_congr (inj.eq_iff)

def pencil : Matrix (ι ⊕ μ) (ι ⊕ κ) P :=
  fromBlocks (lead L) ((X : P) • A.map C) ((X : P) • B.map C) ((X : P) • D.map C)

omit [Fintype ι] in
lemma pencil_eval (z : ℚ) :
    (pencil L A B D).map (evalRingHom z) =
      fromBlocks (1 - z • L) (z • A) (z • B) (z • D) := by
  ext i j
  cases i <;> cases j <;> simp [pencil,lead,Matrix.one_apply,apply_ite] <;> exact mul_comm _ _

omit [Fintype ι] in
lemma pencil_degree (i j) : (pencil L A B D i j).natDegree ≤ 1 := by
  cases i <;> cases j
  · exact lead_degree L _ _
  all_goals
    simp only [pencil,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
    exact natDegree_mul_le.trans (by simp)

private lemma cancel_matrix {Y Z : Matrix μ κ P} :
    (X : P) • Y = (X : P) • Z ↔ Y = Z := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ (X_ne_zero (R := ℚ)) (congrArg (fun N : Matrix μ κ P => N i j) h)

lemma generic_test [Fintype κ] :
    Fintype.card ι < ((pencil L A B D).map generic).rank ↔
      D ≠ 0 ∨ ∃ j < Fintype.card ι, B * L^j * A ≠ 0 := by
  have h : numerator L A B D ≠ 0 ↔ D ≠ 0 ∨ ∃ j < Fintype.card ι, B * L^j * A ≠ 0 := by
    rw [ne_eq,numerator_zero]
    push_neg
    tauto
  rw [← h,pencil,block_rank_map generic (RatFunc.algebraMap_injective ℚ) _ _ _ _ (det_nonzero L),ne_eq,ne_eq,numerator,sub_eq_zero,
    moment,pow_zero,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,smul_comm (lead L).det,cancel_matrix]

end Schur
open Schur
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ]
  (L : Matrix ι ι ℚ) (A : Matrix ι κ ℚ) (B : Matrix μ ι ℚ) (D : Matrix μ κ ℚ)

/-- An integer in the range from zero through the column count suffices
to test the Schur-complement moments. -/
theorem schur_grid_iff :
    (∃ m : ℕ, m ≤ Fintype.card ι + Fintype.card κ ∧
      Fintype.card ι < (fromBlocks (1 - (m : ℚ) • L) ((m : ℚ) • A)
        ((m : ℚ) • B) ((m : ℚ) • D)).rank) ↔
      D ≠ 0 ∨ ∃ j < Fintype.card ι, B * L^j * A ≠ 0 := by
  rw [← generic_test]
  constructor
  · rintro ⟨m,_,h⟩
    rw [← pencil_eval] at h
    exact h.trans_le (specialize_le _ _)
  intro h
  obtain ⟨m,b,le⟩ := grid (pencil L A B D) (pencil_degree L A B D)
  rw [pencil_eval] at le
  exact ⟨m,by simpa only [Fintype.card_sum] using b,h.trans_le le⟩

/-- The rational block pencil exceeds its leading dimension exactly when
the lower-right block or one of the first n moments is nonzero. -/
theorem schur_rank_iff :
    (∃ z : ℚ, Fintype.card ι <
      (fromBlocks (1 - z • L) (z • A) (z • B) (z • D)).rank) ↔
      D ≠ 0 ∨ ∃ j < Fintype.card ι, B * L^j * A ≠ 0 := by
  constructor
  · rintro ⟨z,h⟩
    rw [← pencil_eval] at h
    exact (generic_test _ _ _ _).mp (h.trans_le (specialize_le _ _))
  intro h
  obtain ⟨m,_,e⟩ := (schur_grid_iff L A B D).mpr h
  exact ⟨m,e⟩

end Rigidity.E3.PC
