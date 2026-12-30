import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockScalar
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {K ι κ : Type} [Field K] {d : ℕ} [NeZero d]

/-- The twist contributes u only at the wrap-around. -/
def weight (u : K) (i : Fin d) := if i = 0 then u else 1

def shift (σ : K ≃+* K) (u : K) (x : ι × Fin d → K) (a : ι × Fin d) :=
  weight u a.2 * σ (x (a.1, a.2 - 1))

lemma shift_add (σ : K ≃+* K) (u : K) (x y : ι × Fin d → K) :
    shift σ u (x+y) = shift σ u x + shift σ u y := by
  funext a
  simp [shift,mul_add]

lemma shift_smul (σ : K ≃+* K) (u c : K) (x : ι × Fin d → K) :
    shift σ u (c • x) = σ c • shift σ u x := by
  funext a
  simp [shift,mul_left_comm]

lemma shift_iterate {σ : K ≃+* K} {u : K} (fixed : σ u = u)
    (x : ι × Fin d → K) (a : ι) (i : Fin d) (m : ℕ) :
    (shift σ u)^[m] x (a,i) =
      (∏ j ∈ range m, weight u (i - (j : Fin d))) * σ^[m] (x (a,i-m)) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',shift,ih,map_mul,prod_range_succ',iterate_succ_apply']
    have f (j : Fin d) : σ (weight u j) = weight u j := by
      simp [weight,apply_ite σ,fixed]
    simp only [map_prod,f,Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,
      ← sub_sub,sub_right_comm i (1 : Fin d)]
    ring

lemma shift_pow {σ : K ≃+* K} {u : K} (fixed : σ u = u) (period : σ^[d] = id)
    (x : ι × Fin d → K) : (shift σ u)^[d] x = u • x := by
  funext ⟨a,i⟩
  rw [shift_iterate fixed,period,Fin.natCast_self,sub_zero,prod_range]
  have h : (∏ j : Fin d, weight u (i - j)) = u := by
    rw [prod_eq_single i]
    · simp [weight]
    · intro j _ ne
      simp [weight,sub_eq_zero,ne.symm]
    simp
  simpa using congrArg (fun k => k * x (a,i)) h

/-- Equivariance of the columns implies stability of their span. -/
def Twisted (σ : K ≃+* K) (u : K) (A : Matrix (ι × Fin d) (κ × Fin d) K) :=
  ∀ a b i j, weight u i * σ (A (a,i-1) (b,j-1)) = A (a,i) (b,j) * weight u j

lemma Twisted.mulVec [Fintype κ] {σ : K ≃+* K} {u : K}
    {A : Matrix (ι × Fin d) (κ × Fin d) K} (h : Twisted σ u A) (x : κ × Fin d → K) :
    shift σ u (A *ᵥ x) = A *ᵥ shift σ u x := by
  funext ⟨a,i⟩
  simp only [shift,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,map_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  let e : Equiv.Perm (Fin d) := Equiv.subRight 1
  refine (Equiv.sum_comp e _).symm.trans (sum_congr rfl ?_)
  intro j _
  change weight u i * σ (A (a,i-1) (b,j-1) * x (b,j-1)) = _
  rw [map_mul,← mul_assoc,h,mul_assoc]

lemma Twisted.stable [Fintype κ] {σ : K ≃+* K} {u : K}
    {A : Matrix (ι × Fin d) (κ × Fin d) K} (h : Twisted σ u A) :
    ∀ x ∈ LinearMap.range A.mulVecLin, shift σ u x ∈ LinearMap.range A.mulVecLin := by
  rintro _ ⟨x,rfl⟩
  exact ⟨shift σ u x,(h.mulVec x).symm⟩

end Rigidity.E3.PC
