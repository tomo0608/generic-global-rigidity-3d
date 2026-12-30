import Mathlib.Data.Matrix.Rank
import Mathlib.Combinatorics.Nullstellensatz

/-! Specialization of polynomial matrices on a bounded integer grid.
A full-rank minor is obtained by extracting independent columns first
and independent rows second. Its total degree bounds the grid size. -/
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace Rigidity.E3.PC
variable {K E ι κ α : Type} [Field K] [Field E] [Algebra K E]
  [Fintype ι] [Fintype κ]

theorem rank_minor (A : Matrix ι κ K) :
    ∃ (r : Fin A.rank → ι) (c : Fin A.rank → κ), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨I,f,hf,s,h⟩ := exists_linearIndependent' K A.col
  letI : Fintype I := Fintype.ofInjective f hf
  have size : Fintype.card I = A.rank := by
    rw [rank_eq_finrank_span_cols,← s,finrank_span_eq_card h]
  let e := (Fintype.equivFinOfCardEq size).symm
  let c := f ∘ e
  let B := A.submatrix id c
  have bc : LinearIndependent K B.col := h.comp e e.injective
  have dim : B.rank = A.rank := by
    rw [rank_eq_finrank_span_cols,finrank_span_eq_card bc,Fintype.card_fin]
  obtain ⟨J,g,hg,t,k⟩ := exists_linearIndependent' K B.row
  letI : Fintype J := Fintype.ofInjective g hg
  have count : Fintype.card J = A.rank := by
    rw [← finrank_span_eq_card k,t,← rank_eq_finrank_span_row,dim]
  let b := (Fintype.equivFinOfCardEq count).symm
  refine ⟨g ∘ b,c,?_⟩
  rw [← det_transpose,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff,col_transpose]
  exact k.comp b b.injective

theorem minor_le_rank (A : Matrix ι κ K) {s : ℕ} {r : Fin s → ι} {c : Fin s → κ}
    (h : (A.submatrix r c).det ≠ 0) : s ≤ A.rank := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit] at h
  have ind : LinearIndependent K (A.col ∘ c) := by
    change LinearIndependent K (A.submatrix id c).col
    rw [← Matrix.mulVec_injective_iff]
    intro x y eq
    exact h (funext fun i => congrFun eq (r i))
  rw [rank_eq_finrank_span_cols]
  have m : Module.finrank K (Submodule.span K (Set.range (A.col ∘ c))) ≤
      Module.finrank K (Submodule.span K (Set.range A.col)) :=
    Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
  rwa [finrank_span_eq_card ind,Fintype.card_fin] at m

theorem rank_specialize_le (A : Matrix ι κ (MvPolynomial α K)) (p : α → E)
    (inj : Function.Injective (MvPolynomial.aeval p : MvPolynomial α K →ₐ[K] E))
    (x : α → K) : (A.map (eval x)).rank ≤ (A.map (aeval p)).rank := by
  obtain ⟨r,c,h⟩ := rank_minor (A.map (eval x))
  apply minor_le_rank _ (r := r) (c := c)
  intro z
  have eq : aeval p (A.submatrix r c).det = 0 := by
    rw [AlgHom.map_det]
    exact z
  have zero := inj (eq.trans (map_zero _).symm)
  apply h
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det,zero,map_zero]

private lemma integer_nonzero [CharZero K] [Fintype α] (P : MvPolynomial α K)
    (B : ℕ) (deg : P.totalDegree ≤ B) (nz : P ≠ 0) :
    ∃ x : α → ℕ, (∀ i, x i ≤ B) ∧ eval (fun i => (x i : K)) P ≠ 0 := by
  let S := (range (B+1)).image (Nat.cast : ℕ → K)
  have sz : S.card = B+1 := by
    unfold S
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  by_contra! bad
  apply nz
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    (fun i => (degreeOf_le_totalDegree P i).trans_lt (by rw [sz]; omega))
  intro y hy
  choose x m eq using fun i => mem_image.mp (hy i)
  have bound (i) : x i ≤ B := Nat.lt_succ_iff.mp (mem_range.mp (m i))
  rw [← show (fun i => (x i : K)) = y from funext eq]
  exact bad x bound

omit [Fintype ι] [Fintype κ] in
lemma minor_degree (A : Matrix ι κ (MvPolynomial α K)) (D : ℕ)
    (deg : ∀ i j, (A i j).totalDegree ≤ D) {s : ℕ} (r : Fin s → ι) (c : Fin s → κ) :
    (A.submatrix r c).det.totalDegree ≤ D * s := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finset_prod _ _).trans ?_)
  exact (sum_le_sum (fun i _ => deg (r (π i)) (c i))).trans (by simp [mul_comm])

theorem rank_grid_le [CharZero K] [Fintype α] (A : Matrix ι κ (MvPolynomial α K))
    (p : α → E) (D : ℕ) (deg : ∀ i j, (A i j).totalDegree ≤ D) :
    ∃ x : α → ℕ, (∀ i, x i ≤ D * Fintype.card κ) ∧
      (A.map (aeval p)).rank ≤ (A.map (eval (fun i => (x i : K)))).rank := by
  obtain ⟨r,c,h⟩ := rank_minor (A.map (aeval p))
  have nz : (A.submatrix r c).det ≠ 0 := by
    intro z
    apply h
    have e := congrArg (aeval p : MvPolynomial α K →ₐ[K] E) z
    rw [AlgHom.map_det,map_zero] at e
    exact e
  have bound := (minor_degree A D deg r c).trans
    (Nat.mul_le_mul_left _ (A.map (aeval p)).rank_le_card_width)
  obtain ⟨x,hx,e⟩ := integer_nonzero _ _ bound nz
  refine ⟨x,hx,minor_le_rank _ (r := r) (c := c) ?_⟩
  rw [RingHom.map_det] at e
  exact e

end Rigidity.E3.PC
