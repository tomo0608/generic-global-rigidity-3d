module

public import Rigidity.Euclidean3.LocalRigidity.RankAxioms
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Algebra.DualNumber

@[expose] public section

/-! Differentiate a finite list of polynomial identities at a generic real
tuple. Only the finitely many competitor coordinates have to be adjoined
after choosing a transcendence basis. No smoothness of the competitor is
assumed. -/
noncomputable section
open Finset MvPolynomial
open scoped Classical Differential
namespace Rigidity.E3

lemma dual_derivation {K : Type} [Field K] (g : K →+* TrivSqZeroExt K K)
    (fst : ∀ x, (g x).fst = x) : ∃ D : Derivation ℤ K K, ∀ x, D x = (g x).snd := by
  let d : K →+ K := ⟨⟨fun x => (g x).snd,by simp⟩,by intros; simp⟩
  refine ⟨Derivation.mk' d.toIntLinearMap ?_,fun _ => rfl⟩
  intro a b
  change (g (a*b)).snd = a * (g b).snd + b * (g a).snd
  rw [map_mul,TrivSqZeroExt.snd_mul,fst,fst,smul_eq_mul]
  change _ + (g a).snd * b = _
  rw [mul_comm (g a).snd]

lemma rational_derivation (ι : Type) (w : ι → ℚ) (K : Type) [Field K]
    [Algebra (MvPolynomial ι ℚ) K] [IsFractionRing (MvPolynomial ι ℚ) K] :
    ∃ D : Differential K, ∀ i, D.deriv (algebraMap (MvPolynomial ι ℚ) K (X i)) = (w i : K) := by
  let P := MvPolynomial ι ℚ
  let j := algebraMap P K
  let g : P →+* TrivSqZeroExt K K :=
    eval₂Hom ((TrivSqZeroExt.inlHom K K).comp (j.comp C))
      (fun i => (j (X i), (w i : K)))
  have gx (i : ι) : g (X i) = (j (X i), (w i : K)) :=
    MvPolynomial.eval₂Hom_X' ((TrivSqZeroExt.inlHom K K).comp (j.comp C))
      (fun k => (j (X k), (w k : K))) i
  let π := (TrivSqZeroExt.fstHom K K K).toRingHom
  have first : π.comp g = j := by
    apply MvPolynomial.ringHom_ext
    · exact fun r => DFunLike.congr_fun (RingHom.ext_rat ((π.comp g).comp C) (j.comp C)) r
    intro i
    change (g (X i)).fst = _
    rw [gx]; rfl
  have units (y : nonZeroDivisors P) : IsUnit (g y.val) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit ((π.comp g) y.val)
    rw [first]
    exact IsLocalization.map_units K y
  let G : K →+* TrivSqZeroExt K K := IsLocalization.lift units
  have fg : π.comp G = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors P)
    apply RingHom.ext
    intro p
    change π (G (j p)) = j p
    rw [show G (j p) = g p from IsLocalization.lift_eq units p]
    exact DFunLike.congr_fun first p
  obtain ⟨D,hD⟩ := dual_derivation G (fun x => DFunLike.congr_fun fg x)
  refine ⟨⟨D⟩,fun i => ?_⟩
  change D (j (X i)) = _
  rw [hD,show G (j (X i)) = g (X i) from IsLocalization.lift_eq units (X i)]
  rw [gx]; rfl


lemma independent_derivation {ι : Type} {x : ι → ℝ} (ind : AlgebraicIndependent ℚ x)
    (w : ι → ℚ) :
    let K := IntermediateField.adjoin ℚ (Set.range x)
    ∃ D : Differential K, ∀ i, ∃ z : K, z.val = x i ∧ (D.deriv z).val = (w i : ℝ) := by
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let F := FractionRing (MvPolynomial ι ℚ)
  obtain ⟨D,hD⟩ := rational_derivation ι w F
  letI : Differential F := D
  letI : Algebra ℚ F := OreLocalization.instAlgebra (R := MvPolynomial ι ℚ) (S := nonZeroDivisors _)
  let e := ind.aevalEquivField.toRingEquiv
  refine ⟨Differential.equiv e.symm,fun i => ?_⟩
  let v := algebraMap (MvPolynomial ι ℚ) F (X i)
  refine ⟨e v,?_,?_⟩
  · exact (ind.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X x i)
  change ((e (D.deriv (e.symm (e v)))) : K).val = _
  rw [RingEquiv.symm_apply_apply,show D.deriv v = _ from hD i,map_ratCast]
  exact map_ratCast (algebraMap K ℝ) _

/-- Prescribe a rational velocity on independent coordinates while extending
a derivation to a field containing an arbitrary extra finite tuple. -/
theorem extend_derivation {ι κ : Type} [Finite κ] {x : ι → ℝ}
    (ind : AlgebraicIndependent ℚ x) (w : ι → ℚ) (y : κ → ℝ) :
    ∃ K : IntermediateField ℚ ℝ, ∃ D : Differential K,
      (∀ i, ∃ z : K, z.val = x i ∧ (D.deriv z).val = (w i : ℝ)) ∧
      ∀ j, ∃ z : K, z.val = y j := by
  obtain ⟨T,sub,basis⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ id (Set.range x) from ind.to_subtype_range)
  let a : ι → T := fun i => ⟨x i,sub (Set.mem_range_self _)⟩
  let w' : T → ℚ := Function.extend a w 0
  have ha : Function.Injective a := fun _ _ he => ind.injective (congrArg Subtype.val he)
  have hw (i) : w' (a i) = w i := ha.extend_apply w 0 i
  let F := IntermediateField.adjoin ℚ (Set.range (fun t : T => (t : ℝ)))
  obtain ⟨D,hD⟩ := independent_derivation basis.1 w'
  letI : Differential F := D
  haveI : Algebra.IsAlgebraic F ℝ := basis.isAlgebraic_field
  let E := IntermediateField.adjoin F (Set.range y)
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    (fun r _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) r).isIntegral)
  let K := E.restrictScalars ℚ
  let d : Differential E := inferInstance
  refine ⟨K,d,?_,?_⟩
  · intro i
    obtain ⟨z,eq,der⟩ := hD (a i)
    refine ⟨algebraMap F E z,?_,?_⟩
    · exact eq
    change (algebraMap E ℝ) ((algebraMap F E z)′) = _
    rw [deriv_algebraMap,← hw i]
    exact der
  intro j
  exact ⟨⟨y j,IntermediateField.subset_adjoin F _ (Set.mem_range_self _)⟩,rfl⟩

end Rigidity.E3
