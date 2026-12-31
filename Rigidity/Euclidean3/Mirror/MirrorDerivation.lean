module

public import Rigidity.Euclidean3.Mirror.MirrorStationary

@[expose] public section

/-! Algebraic differentiation in §8. Extend the coordinate partDs
to the real field by compatible finite algebraic extensions. This permits
successive differentiations and arbitrary real directions. -/
noncomputable section
open Finset Matrix Differential
open scoped Classical IntermediateField Differential
namespace Rigidity.E3.Mirror

abbrev Diff := Derivation ℤ ℝ ℝ

private lemma diff_mul {K : Type} [Field K] [Differential K] (a b : K) :
    (a*b)′ = a * b′ + b * a′ := Derivation.leibniz Differential.deriv a b

lemma algebraic_extension (F : IntermediateField ℚ ℝ) [Differential F]
    [Algebra.IsAlgebraic F ℝ] : ∃ D : Diff, ∀ a : F, D a.val = a′.val := by
  haveI fd (x : ℝ) : FiniteDimensional F F⟮x⟯ :=
    IntermediateField.finiteDimensional_adjoin fun a _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := F) a).isIntegral
  let d := fun x : ℝ => ((⟨x,IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)′).val
  have eq (K : IntermediateField F ℝ) [FiniteDimensional F K] (a : K) :
      d a.val = a′.val := by
    let e := IntermediateField.inclusion (IntermediateField.adjoin_simple_le_iff.mpr a.property)
    exact congrArg Subtype.val (algHom_deriv' e e.injective
      ⟨a.val,IntermediateField.mem_adjoin_simple_self F _⟩)
  have ops (K : IntermediateField F ℝ) [FiniteDimensional F K] (a b : K) :
      d (a+b).val = d a.val + d b.val ∧
      d (a*b).val = a.val * d b.val + b.val * d a.val := by
    rw [eq K (a+b),eq K a,eq K b,eq K (a*b)]
    constructor
    · exact congrArg Subtype.val (map_add Differential.deriv a b)
    exact congrArg Subtype.val (diff_mul a b)
  have pair (x y : ℝ) : d (x+y) = d x + d y ∧ d (x*y) = x * d y + y * d x := by
    let K := IntermediateField.adjoin F ({x,y} : Set ℝ)
    haveI : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin fun a _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := F) a).isIntegral
    let a : K := ⟨x,IntermediateField.subset_adjoin F _ (by simp)⟩
    let b : K := ⟨y,IntermediateField.subset_adjoin F _ (by simp)⟩
    exact ops K a b
  let g : ℝ →+ ℝ := ⟨⟨d,by simpa using (pair 0 0).1.symm⟩,fun x y => (pair x y).1⟩
  refine ⟨Derivation.mk' g.toIntLinearMap (fun x y => (pair x y).2),fun a => ?_⟩
  let K := F⟮a.val⟯
  have b := eq K (algebraMap F K a)
  rw [deriv_algebraMap] at b
  exact b

theorem prescribed {ι : Type} [Fintype ι] {x : ι → ℝ} (hp : AlgebraicIndependent ℚ x)
    (u : ι → ℝ) : ∃ D : Diff, ∀ i, D (x i) = u i := by
  obtain ⟨T,sub,basis⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ id (Set.range x) from hp.to_subtype_range)
  let a : ι → T := fun i => ⟨x i,sub (Set.mem_range_self _)⟩
  have ha : Function.Injective a := fun _ _ he => hp.injective (congrArg Subtype.val he)
  let F := IntermediateField.adjoin ℚ (Set.range (fun t : T => (t : ℝ)))
  haveI : Algebra.IsAlgebraic F ℝ := basis.isAlgebraic_field
  have partD (i : ι) : ∃ D : Diff, ∀ j, D (x j) = if j = i then 1 else 0 := by
    let w := fun j : ι => if j = i then (1 : ℚ) else 0
    let w' : T → ℚ := Function.extend a w 0
    obtain ⟨d,h⟩ := independent_derivation basis.1 w'
    letI : Differential F := d
    obtain ⟨D,e⟩ := algebraic_extension F
    refine ⟨D,fun j => ?_⟩
    obtain ⟨b,hb,k⟩ := h (a j)
    have eq : b.val = x j := hb
    rw [← eq,e]
    exact k.trans (by rw [show w' (a j) = w j from ha.extend_apply w 0 j]; simp [w,apply_ite])
  choose D e using partD
  let ev (x : ℝ) : Diff →+ ℝ := ⟨⟨fun d => d x,rfl⟩,by intros; rfl⟩
  refine ⟨∑ i, u i • D i,fun j => ?_⟩
  change ev (x j) (∑ i, u i • D i) = u j
  rw [map_sum]
  simp [ev,Derivation.smul_apply,e,mul_ite]

def diff {m : ℕ} (D : Diff) (x : Point m) : Point m := fun k => D (x k)

lemma prescribe {n m : ℕ} {p : Config n m} (hp : AlgebraicGeneric p) (u : Config n m) :
    ∃ D : Diff, ∀ i, diff D (p i) = u i := by
  obtain ⟨D,e⟩ := prescribed hp (flat u)
  exact ⟨D,fun i => funext fun k => e (i,k)⟩

variable {m : ℕ}
lemma diff_dot (D : Diff) (x y : Point m) :
    D (x ⬝ᵥ y) = x ⬝ᵥ diff D y + y ⬝ᵥ diff D x := by
  simp [dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,sum_add_distrib,diff]

@[simp] lemma diff_zero (D : Diff) : diff D (0 : Point m) = 0 := by ext; simp [diff]
lemma diff_sub (D : Diff) (x y : Point m) : diff D (x-y) = diff D x - diff D y := by
  ext; simp [diff]

lemma diff_smul (D : Diff) (c : ℝ) (x : Point m) :
    diff D (c • x) = c • diff D x + D c • x := by
  ext; simp [diff,Derivation.leibniz,mul_comm]

lemma diff_sq (D : Diff) (x y : Point 3) :
    D (sq x y) = 2 * ((x-y) ⬝ᵥ (diff D x - diff D y)) := by
  have h : sq x y = (x-y) ⬝ᵥ (x-y) := by simp [sq,measure_sq,dotProduct,pow_two]
  rw [h,diff_dot,diff_sub,two_mul]

end Rigidity.E3.Mirror
