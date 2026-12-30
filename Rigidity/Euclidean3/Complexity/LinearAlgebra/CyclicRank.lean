import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Divisibility of the rank of a cyclically invariant matrix.
Iterated images of a basis yield a twisted determinant recurrence.
Applying the integer value only at nonzero terms handles the zero
dimensional space and the zeroth iterate uniformly. -/
noncomputable section
open Matrix Module
namespace Rigidity.E3.PC

private lemma twisted_dvd {K : Type} [Field K] {d r : ℕ}
    (σ : K ≃+* K) (val : K → ℤ)
    (vm : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y)
    (vs : ∀ x, val (σ x) = val x) (u : K) (vu : val u = 1) (nu : u ≠ 0)
    (a : ℕ → K) (a0 : a 0 = 1) (ad : a d = u ^ r)
    (step : ∀ i, a (i+1) = a 1 * σ (a i)) : d ∣ r := by
  have one : val 1 = 0 := by
    have h := vm (one_ne_zero (α := K)) one_ne_zero
    rw [one_mul] at h
    omega
  have power (k : ℕ) : val (u ^ k) = k := by
    induction k with
    | zero => rw [pow_zero,one,Nat.cast_zero]
    | succ k ih => rw [pow_succ,vm (pow_ne_zero _ nu) nu,ih,vu,Nat.cast_succ]
  have count (k : ℕ) (h : a k ≠ 0) : val (a k) = k * val (a 1) := by
    induction k with
    | zero => rw [a0,one,Nat.cast_zero,zero_mul]
    | succ k ih =>
      rw [step] at h ⊢
      obtain ⟨x,y⟩ := mul_ne_zero_iff.mp h
      have z : a k ≠ 0 := fun e => y (by rw [e,map_zero])
      rw [vm x y,vs,ih z,Nat.cast_succ,add_mul,one_mul,add_comm]
  have e := count d (by rw [ad]; exact pow_ne_zero _ nu)
  rw [ad,power] at e
  exact Int.natCast_dvd_natCast.mp ⟨_,e⟩

theorem semilinear_finrank_dvd {K E : Type} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {d : ℕ}
    (σ : K ≃+* K) (val : K → ℤ)
    (vm : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y)
    (vs : ∀ x, val (σ x) = val x) (u : K) (vu : val u = 1) (nu : u ≠ 0)
    (L : E →ₛₗ[σ.toRingHom] E) (pow : ∀ x, L^[d] x = u • x) : d ∣ finrank K E := by
  let b := finBasis K E
  let M (k : ℕ) : Matrix (Fin (finrank K E)) (Fin (finrank K E)) K :=
    .of fun i j => b.equivFun (L^[k] (b j)) i
  have start : M 0 = 1 := by
    ext i j
    simp only [M,of_apply,Function.iterate_zero_apply,Basis.equivFun_self,one_apply,eq_comm]
  have last : M d = u • (1 : Matrix (Fin (finrank K E)) (Fin (finrank K E)) K) := by
    ext i j
    simp only [M,of_apply,pow,map_smul,Pi.smul_apply,Basis.equivFun_self,smul_apply,one_apply,eq_comm]
  have step (k : ℕ) : M (k+1) = M 1 * σ.mapMatrix (M k) := by
    ext i j
    let x := L^[k] (b j)
    have h := congrArg (fun y => b.equivFun (L y) i) (b.sum_equivFun x)
    simp only [map_sum,LinearMap.map_smulₛₗ,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [mul_apply]
    simp only [M,of_apply,Function.iterate_succ_apply',Function.iterate_zero_apply]
    exact h.symm.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  refine twisted_dvd σ val vm vs u vu nu (fun k => (M k).det) ?_ ?_ ?_
  all_goals dsimp only
  · rw [start,det_one]
  · rw [last,det_smul,det_one,mul_one,Fintype.card_fin]
  intro i
  rw [step,det_mul,σ.map_det]

/-- A semilinear symmetry on the image whose d-th power is a scalar
with valuation one forces the rank to be a multiple of d. -/
theorem rank_dvd {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] {d : ℕ}
    (σ : K ≃+* K) (val : K → ℤ)
    (vm : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y)
    (vs : ∀ x, val (σ x) = val x) (u : K) (vu : val u = 1) (nu : u ≠ 0)
    (A : Matrix ι κ K) (T : (ι → K) → (ι → K))
    (add : ∀ x y, T (x+y) = T x + T y) (sem : ∀ c x, T (c • x) = σ c • T x)
    (pow : ∀ x, T^[d] x = u • x)
    (stable : ∀ x ∈ LinearMap.range A.mulVecLin, T x ∈ LinearMap.range A.mulVecLin) :
    d ∣ A.rank := by
  let W := LinearMap.range A.mulVecLin
  let L : W →ₛₗ[σ.toRingHom] W :=
    { toFun := fun x => ⟨T x,stable _ x.property⟩
      map_add' := fun x y => Subtype.ext (add x y)
      map_smul' := fun c x => Subtype.ext (sem c x) }
  have coe (k : ℕ) (x : W) : (L^[k] x).val = T^[k] x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg T ih
  exact semilinear_finrank_dvd σ val vm vs u vu nu L
    (fun x => Subtype.ext ((coe d x).trans (pow x.val)))

end Rigidity.E3.PC
