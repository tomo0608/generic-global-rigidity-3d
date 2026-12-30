import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The cyclic automorphism of the two-parameter coefficient field.
The inner variable is multiplied by a root of unity. The outer
variable and its degree function are fixed. -/
noncomputable section
open RatFunc
open scoped Polynomial

namespace Rigidity.E3.PC

abbrev L (K : Type*) [Field K] := RatFunc K
abbrev E (K : Type*) [Field K] := RatFunc (L K)

variable {K : Type*} [Field K] (ζ : K) [NeZero ζ]

/-- Substitute ζX for X in the inner rational function field. -/
def twist : L K ≃+* L K :=
  letI : Invertible ζ := invertibleOfNonzero (NeZero.ne ζ)
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquivCMulXAddC ζ 0).toRingEquiv

@[simp] theorem twist_C (c : K) : twist ζ (C c) = C c := by
  letI : Invertible ζ := invertibleOfNonzero (NeZero.ne ζ)
  rw [← RatFunc.algebraMap_C,twist,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [Polynomial.algebraMap_eq]

@[simp] theorem twist_X : twist ζ X = C ζ * X := by
  letI : Invertible ζ := invertibleOfNonzero (NeZero.ne ζ)
  rw [← RatFunc.algebraMap_X,twist,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

/-- Apply the inner substitution coefficientwise in the outer variable. -/
def τ : E K ≃+* E K :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (twist ζ))

theorem τ_polynomial (p : Polynomial (L K)) :
    τ ζ (algebraMap (Polynomial (L K)) (E K) p) =
      algebraMap (Polynomial (L K)) (E K) (p.map (twist ζ).toRingHom) := by
  rw [τ,IsFractionRing.ringEquivOfRingEquiv_algebraMap,Polynomial.mapEquiv_apply]
  rfl

@[simp] theorem τ_X : τ ζ X = X := by
  rw [← RatFunc.algebraMap_X,τ_polynomial,Polynomial.map_X]

@[simp] theorem τ_C (x : L K) : τ ζ (C x) = C (twist ζ x) := by
  rw [← RatFunc.algebraMap_C,τ_polynomial,Polynomial.map_C,RatFunc.algebraMap_C]
  rfl

@[simp] theorem τ_C_C (c : K) : τ ζ (C (C c)) = C (C c) := by rw [τ_C,twist_C]

@[simp] theorem τ_C_X : τ ζ (C X) = C (C ζ) * C (X : L K) := by rw [τ_C,twist_X,map_mul]

@[simp] theorem iterate_twist_C (i : ℕ) (c : K) : (twist ζ)^[i] (C c) = C c :=
  Function.iterate_fixed (twist_C ζ c) i

@[simp] theorem iterate_twist_X (i : ℕ) : (twist ζ)^[i] X = C ζ ^ i * X := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,map_mul,map_pow,twist_C,twist_X,pow_succ,mul_assoc]

@[simp] theorem iterate_τ_X (i : ℕ) : (τ ζ)^[i] X = X :=
  Function.iterate_fixed (τ_X ζ) i

theorem iterate_τ_C (i : ℕ) (x : L K) : (τ ζ)^[i] (C x) = C ((twist ζ)^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,τ_C,Function.iterate_succ_apply']

@[simp] theorem iterate_τ_C_C (i : ℕ) (c : K) : (τ ζ)^[i] (C (C c)) = C (C c) :=
  Function.iterate_fixed (τ_C_C ζ c) i

@[simp] theorem iterate_τ_C_X (i : ℕ) : (τ ζ)^[i] (C X) = C (C ζ) ^ i * C (X : L K) := by
  rw [iterate_τ_C,iterate_twist_X,map_mul,map_pow]

private theorem iterate_id_of_generators {F : Type*} [Field F] (e : RatFunc F ≃+* RatFunc F)
    (n : ℕ) (c : ∀ a : F, e^[n] (C a) = C a) (x : e^[n] X = X) : e^[n] = id := by
  let f := e.toRingHom ^ n
  have eq : ⇑f = e^[n] := RingHom.coe_pow e.toRingHom n
  have poly : f.comp (algebraMap F[X] (RatFunc F)) = algebraMap F[X] (RatFunc F) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,RatFunc.algebraMap_C,eq,c]
    rw [RingHom.comp_apply,RatFunc.algebraMap_X,eq,x]
  have same : f = RingHom.id _ := IsFractionRing.ringHom_ext (A := F[X])
    (fun p => DFunLike.congr_fun poly p)
  rw [← eq,same]; rfl

variable {ζ} {d : ℕ}

theorem iterate_twist_eq_id (hz : IsPrimitiveRoot ζ d) : (twist ζ)^[d] = id := by
  apply iterate_id_of_generators _ _ (iterate_twist_C ζ d)
  rw [iterate_twist_X,← map_pow,hz.pow_eq_one,map_one,one_mul]

theorem iterate_τ_eq_id (hz : IsPrimitiveRoot ζ d) : (τ ζ)^[d] = id := by
  apply iterate_id_of_generators _ _ _ (iterate_τ_X ζ d)
  intro a
  rw [iterate_τ_C,iterate_twist_eq_id hz]; rfl

variable (ζ)

theorem intDegree_τ_polynomial (p : Polynomial (L K)) :
    intDegree (τ ζ (algebraMap (Polynomial (L K)) (E K) p)) =
      intDegree (algebraMap (Polynomial (L K)) (E K) p) := by
  rw [τ_polynomial,intDegree_polynomial,intDegree_polynomial,
    Polynomial.natDegree_map_eq_of_injective (f := (twist ζ).toRingHom) (twist ζ).injective]

@[simp] theorem intDegree_τ (x : E K) : intDegree (τ ζ x) = intDegree x := by
  by_cases hx : x = 0
  · simp [hx]
  let q := algebraMap (Polynomial (L K)) (E K) x.denom
  have hq : q ≠ 0 := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have eq : x * q = algebraMap (Polynomial (L K)) (E K) x.num :=
    (div_eq_iff hq).mp x.num_div_denom |>.symm
  apply add_right_cancel (b := intDegree q)
  conv_lhs => rhs; rw [← intDegree_τ_polynomial ζ x.denom]
  rw [← intDegree_mul ((map_ne_zero_iff _ (τ ζ).injective).mpr hx)
    ((map_ne_zero_iff _ (τ ζ).injective).mpr hq),← map_mul,← intDegree_mul hx hq,eq,
    intDegree_τ_polynomial]

@[simp] theorem intDegree_iterate_τ (i : ℕ) (x : E K) :
    intDegree ((τ ζ)^[i] x) = intDegree x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',intDegree_τ,ih]

end Rigidity.E3.PC
