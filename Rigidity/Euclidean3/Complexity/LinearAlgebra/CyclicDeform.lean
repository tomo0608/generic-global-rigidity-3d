import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicRound
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicInterpolation
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {K ι κ : Type} [Field K] {d : ℕ} [NeZero d]

open MvPolynomial

def diagonal (M : Matrix (Fin d) (Fin d) K) (k i : Fin d) := M i (i+k)

def curve (ζ : K) (M : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) (MvPolynomial Bool K) :=
  .of fun i j => (if i < j then X true else 1) *
    interp ζ (diagonal M (j-i)) (C (ζ ^ i.val) * X false)

variable {ζ : K} (M : Matrix (Fin d) (Fin d) K)

lemma curve_degree (ζ : K) (i j : Fin d) : (curve ζ M i j).totalDegree ≤ d := by
  unfold curve
  rw [Matrix.of_apply]
  have h : (if i < j then (X true : MvPolynomial Bool K) else 1).totalDegree ≤ 1 := by
    split <;> simp
  have p := NeZero.ne d
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add h (interp_deg _ _ _)).trans (by omega))

lemma curve_one (hz : IsPrimitiveRoot ζ d) :
    (curve ζ M).map (eval fun _ => (1 : K)) = M := by
  ext i j
  simp only [Matrix.map_apply,curve,Matrix.of_apply,map_mul,interp_one hz,diagonal,
    add_comm i (j - i),sub_add_cancel]
  split <;> simp

variable [NeZero ζ]

omit [NeZero d] in
lemma curve_eval (i j : Fin d) :
    aeval (params K) (curve ζ M i j) =
      block (τ ζ) RatFunc.X (fun k => aeval (params K) (interp ζ (diagonal M k) (X false))) i j := by
  simp only [curve,Matrix.of_apply,map_mul,interp_twist,block]
  split <;> simp

lemma curve_twist (hz : IsPrimitiveRoot ζ d) (i j : Fin d) :
    weight (RatFunc.X : E K) i * τ ζ (aeval (params K) (curve ζ M (i-1) (j-1))) =
      aeval (params K) (curve ζ M i j) * weight RatFunc.X j := by
  rw [curve_eval,curve_eval]
  exact block_twist (τ_X ζ) (iterate_τ_eq_id hz) _ _ _

variable {α : Type} [Fintype α] [Fintype ι] [Fintype κ] [CharZero K]
  (B : Matrix ι κ K) (A : α → Matrix ι κ K) (N : α → Matrix (Fin d) (Fin d) K)

def candidate (ζ : K) (N : α → Matrix (Fin d) (Fin d) K) (x : Bool → ℕ) (l : α) :=
  (curve ζ (N l)).map (eval fun i => (x i : K))

/-- One of at most (d² times the column count plus one)² explicitly
specified substitutions rounds the rank up to a multiple of d. -/
theorem round_one (hz : IsPrimitiveRoot ζ d) :
    ∃ x : Bool → ℕ, (∀ j, x j ≤ d * (Fintype.card κ * d)) ∧
      (blow B A N).rank ≤ (blow B A (candidate ζ N x)).rank ∧
      d ∣ (blow B A (candidate ζ N x)).rank := by
  obtain ⟨x,hx,best,div⟩ := round_grid B A (fun l => curve ζ (N l)) hz
    (fun l => curve_degree _ _) (fun l => curve_twist _ hz)
  have h := best (fun _ => 1)
  simp only [deform_eval,curve_one _ hz] at h div
  exact ⟨x,hx,h,div⟩

end Rigidity.E3.PC
