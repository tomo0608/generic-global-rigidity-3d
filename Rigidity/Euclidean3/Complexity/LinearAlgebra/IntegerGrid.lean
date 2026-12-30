import Rigidity.Euclidean3.Geometry.Anchors
import Mathlib.Combinatorics.Nullstellensatz

/-! An integer placement of bounded height attains the generic rank.
A basis of the rigidity rows has a nonzero Gram determinant of total
degree at most twice its size. Interpolation on the rational grid then
gives an integer witness, without choosing generic real input data. -/
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace Rigidity.E3
variable {n d : ℕ}

/-- A nonzero rational polynomial of total degree at most D has a
nonzero specialization on the grid with coordinates from 0 through D. -/
theorem polynomial_grid (P : Four.Poly n d) (D : ℕ) (deg : P.totalDegree ≤ D) (nz : P ≠ 0) :
    ∃ p : Fin n → Fin d → ℕ, (∀ i k, p i k ≤ D) ∧
      Four.evaluate (fun i k => (p i k : ℝ)) P ≠ 0 := by
  let S := (range (D+1)).image (Nat.cast : ℕ → ℚ)
  have sz : S.card = D+1 := by
    unfold S
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  by_contra! bad
  apply nz
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    (fun i => (degreeOf_le_totalDegree P i).trans_lt (by rw [sz]; omega))
  intro x hx
  choose z mem eq using fun i => mem_image.mp (hx i)
  let p := fun i k => z (i,k)
  have bound (i k) : p i k ≤ D := Nat.lt_succ_iff.mp (mem_range.mp (mem (i,k)))
  have h : (algebraMap ℚ ℝ).comp (eval x) = Four.evaluate (fun i k => (p i k : ℝ)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Four.evaluate]
    intro i
    simp [Four.evaluate,flat,p,← eq i]
  apply (algebraMap ℚ ℝ).injective
  rw [map_zero,← RingHom.comp_apply,h]
  exact bad p bound

/-- Each rigidity row is linear. Each Gram entry therefore has degree
at most two, and the determinant has one factor per edge. -/
theorem rowPolynomial_degree {G : Graph n} (σ : Slot G d → Bool) :
    (Four.rowPolynomial 1 σ).totalDegree ≤ 2 * Fintype.card (Edge G) := by
  let M := Four.rowMatrix (Four.symbolic 1 σ)
  have linear (i : Slot G d) : (Four.symbolic 1 σ i).totalDegree ≤ 1 := by
    unfold Four.symbolic
    rw [pow_one]
    apply (totalDegree_mul _ _).trans
    have h := totalDegree_sub (X (src i.1,i.2) : Four.Poly n d) (X (dst i.1,i.2))
    split <;> simpa [totalDegree_neg] using h
  have entry (e i) : (M e i).totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans
    apply max_le <;> split <;> first | exact linear _ | simp
  have gram (e f) : ((M * Mᵀ) e f).totalDegree ≤ 2 := by
    rw [mul_apply]
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (entry e i) (entry f i))
  change (M * Mᵀ).det.totalDegree ≤ _
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finset_prod _ _).trans ?_)
  exact (sum_le_sum (fun i _ => gram (π i) i)).trans (by simp [mul_comm])

/-- The Euclidean three-dimensional rank can be witnessed by integers
of size at most six times the number of labelled vertices. -/
theorem rank_grid (G : Graph n) :
    ∃ p : Fin n → Fin 3 → ℕ, (∀ i k, p i k ≤ 6*n) ∧
      rowRank G 2 (fun i k => (p i k : ℝ)) = rank G univ := by
  obtain ⟨x,hx⟩ := generic_exists n
  obtain ⟨H,sub,sp,ind⟩ := basis_rows G 2 x
  have size : Fintype.card (Edge H) ≤ n * 3 := by
    rw [← rank_independent ind]
    simpa [Config,Point,Module.finrank_pi_fintype] using (rowMap H 2 x).finrank_range_le
  have two : (2 : ℝ) = (↑(1 : ℕ) : ℝ) + 1 := by norm_num
  have nz : Four.rowPolynomial 1 (Four.signs H 1 x) ≠ 0 :=
    (Four.generic_independent_iff 1 hx).mp (two ▸ ind)
  obtain ⟨p,bound,nv⟩ := polynomial_grid _ (6*n)
    ((rowPolynomial_degree _).trans (by omega)) nz
  let y : Config n 3 := fun i k => (p i k : ℝ)
  have iy : IndependentAt H 2 y := by
    rw [two]
    unfold IndependentAt
    rw [Four.weights_integer]
    simpa [Four.signs] using (Four.eval_rowPolynomial 1 (Four.signs H 1 x) y).mp nv
  have all : restrict G univ = G := by ext; simp [restrict]
  refine ⟨p,bound,?_⟩
  rw [rank_at_generic hx,all]
  apply le_antisymm (at_generic hx y G)
  exact (rank_mono_spans sp).trans (le_trans
    ((rank_independent ind).trans (rank_independent iy).symm).le (rank_mono sub))

end Rigidity.E3
