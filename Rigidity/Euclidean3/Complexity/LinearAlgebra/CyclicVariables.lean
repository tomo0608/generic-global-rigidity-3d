import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicField
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The two parameters of the cyclic coefficient field are algebraically
independent over the ground field. Evaluation factors through two ordinary
polynomial rings, with the inner variable evaluated first. -/
noncomputable section
open RatFunc
open scoped Polynomial

namespace Rigidity.E3.PC

variable {K : Type*} [Field K]

@[simp] theorem algebraMap_E (c : K) : algebraMap K (E K) c = C (C c) := rfl

theorem tower_E (K : Type*) [Field K] : IsScalarTower K (L K) (E K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The inner variable has index false and the outer variable has index true. -/
def params (K : Type*) [Field K] : Bool → E K :=
  fun b => if b then X else C (X : L K)

@[simp] theorem params_false (K : Type*) [Field K] : params K false = C (X : L K) := rfl
@[simp] theorem params_true (K : Type*) [Field K] : params K true = X := rfl

@[simp] theorem params_aeval_C (c : K) :
    MvPolynomial.aeval (params K) (MvPolynomial.C c) = C (C c) := by
  rw [MvPolynomial.aeval_C,algebraMap_E]

private def index : Bool → Option Unit := fun b => if b then none else some ()

theorem params_injective (K : Type*) [Field K] :
    Function.Injective (MvPolynomial.aeval (R := K) (params K)) := by
  let inner : MvPolynomial Unit K →+* L K :=
    (algebraMap K[X] (L K)).comp (MvPolynomial.pUnitAlgEquiv K).toRingEquiv.toRingHom
  have inj : Function.Injective inner :=
    (RatFunc.algebraMap_injective K).comp (MvPolynomial.pUnitAlgEquiv K).injective
  let rename := (MvPolynomial.rename (R := K) index).toRingHom
  let split := (MvPolynomial.optionEquivLeft K Unit).toRingEquiv.toRingHom
  let outer := algebraMap (Polynomial (L K)) (E K)
  have eq : (MvPolynomial.aeval (R := K) (params K)).toRingHom =
      outer.comp ((Polynomial.mapRingHom inner).comp (split.comp rename)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [outer,inner,split,rename,MvPolynomial.optionEquivLeft_C,MvPolynomial.pUnitAlgEquiv_apply]
    intro b
    cases b <;> simp [outer,inner,split,rename,index,MvPolynomial.optionEquivLeft_X_some,
      MvPolynomial.optionEquivLeft_X_none,MvPolynomial.pUnitAlgEquiv_apply]
  have hi : Function.Injective index := by
    intro a b
    cases a <;> cases b <;> simp [index]
  change Function.Injective (MvPolynomial.aeval (R := K) (params K)).toRingHom
  rw [eq]
  exact (RatFunc.algebraMap_injective (L K)).comp ((Polynomial.map_injective inner inj).comp
    ((MvPolynomial.optionEquivLeft K Unit).injective.comp (MvPolynomial.rename_injective index hi)))

theorem params_independent (K : Type*) [Field K] : AlgebraicIndependent K (params K) :=
  params_injective K

end Rigidity.E3.PC
