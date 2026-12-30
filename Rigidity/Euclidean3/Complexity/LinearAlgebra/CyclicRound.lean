import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicMatrix
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicVariables
import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {K ι κ : Type} [Field K] {d : ℕ} [NeZero d]

open MvPolynomial
variable {α : Type} [Fintype α]

/-- Affine linear matrix with d by d matrix arguments. -/
def blow (B : Matrix ι κ K) (A : α → Matrix ι κ K)
    (M : α → Matrix (Fin d) (Fin d) K) : Matrix (ι × Fin d) (κ × Fin d) K :=
  .of fun a b => (if a.2 = b.2 then B a.1 b.1 else 0) +
    ∑ l, A l a.1 b.1 * M l a.2 b.2

def deform (B : Matrix ι κ K) (A : α → Matrix ι κ K)
    (P : α → Matrix (Fin d) (Fin d) (MvPolynomial Bool K)) :
    Matrix (ι × Fin d) (κ × Fin d) (MvPolynomial Bool K) :=
  .of fun a b => C (if a.2 = b.2 then B a.1 b.1 else 0) +
    ∑ l, C (A l a.1 b.1) * P l a.2 b.2

variable (B : Matrix ι κ K) (A : α → Matrix ι κ K)
  (P : α → Matrix (Fin d) (Fin d) (MvPolynomial Bool K))

omit [NeZero d] in
lemma deform_eval (x : Bool → K) :
    (deform B A P).map (eval x) = blow B A (fun l => (P l).map (eval x)) := by
  ext a b
  simp [deform,blow]

omit [NeZero d] in
lemma deform_degree (deg : ∀ l i j, (P l i j).totalDegree ≤ d)
    (a : ι × Fin d) (b : κ × Fin d) :
    (deform B A P a b).totalDegree ≤ d := by
  unfold deform
  rw [Matrix.of_apply]
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
  intro l _
  exact (totalDegree_mul _ _).trans (by simpa using deg l a.2 b.2)

lemma deform_twisted (ζ : K) [NeZero ζ]
    (tw : ∀ l i j, weight (RatFunc.X : E K) i * τ ζ (aeval (params K) (P l (i-1) (j-1))) =
      aeval (params K) (P l i j) * weight RatFunc.X j) :
    Twisted (τ ζ) RatFunc.X ((deform B A P).map (aeval (params K))) := by
  intro a b i j
  simp only [Matrix.map_apply,deform,Matrix.of_apply,sub_left_inj,map_add,map_sum,map_mul,
    params_aeval_C,τ_C_C,mul_add,add_mul,mul_sum,sum_mul]
  congr 1
  · by_cases h : i = j
    · simp [h,mul_comm]
    simp [h]
  apply sum_congr rfl
  intro l _
  rw [mul_left_comm,tw,mul_assoc]

variable [Fintype ι] [Fintype κ]

theorem twisted_dvd {ζ : K} [NeZero ζ] (hz : IsPrimitiveRoot ζ d)
    {D : Matrix (ι × Fin d) (κ × Fin d) (E K)} (tw : Twisted (τ ζ) RatFunc.X D) :
    d ∣ D.rank :=
  rank_dvd (τ ζ) RatFunc.intDegree (fun hx hy => RatFunc.intDegree_mul hx hy)
    (intDegree_τ ζ) _ RatFunc.intDegree_X RatFunc.X_ne_zero _
    (shift (τ ζ) RatFunc.X) (shift_add _ _) (shift_smul _ _)
    (shift_pow (τ_X ζ) (iterate_τ_eq_id hz)) tw.stable

theorem round_grid [CharZero K] {ζ : K} [NeZero ζ] (hz : IsPrimitiveRoot ζ d)
    (deg : ∀ l i j, (P l i j).totalDegree ≤ d)
    (tw : ∀ l i j, weight (RatFunc.X : E K) i * τ ζ (aeval (params K) (P l (i-1) (j-1))) =
      aeval (params K) (P l i j) * weight RatFunc.X j) :
    ∃ x : Bool → ℕ, (∀ j, x j ≤ d * (Fintype.card κ * d)) ∧
      (∀ y : Bool → K, (deform B A P |>.map (eval y)).rank ≤
        (deform B A P |>.map (eval (fun i => (x i : K)))).rank) ∧
      d ∣ (deform B A P |>.map (eval (fun i => (x i : K)))).rank := by
  have h := twisted_dvd hz (deform_twisted B A P ζ tw)
  obtain ⟨x,b,le⟩ := rank_grid_le (deform B A P) (params K) d (deform_degree B A P deg)
  have hi := rank_specialize_le (deform B A P) (params K) (params_injective K)
  exact ⟨x,by simpa using b,fun y => (hi y).trans le,(le.antisymm (hi _)) ▸ h⟩

end Rigidity.E3.PC
