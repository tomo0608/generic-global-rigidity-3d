module

public import Mathlib.Analysis.Real.Cardinality
public import Rigidity.Euclidean3.Geometry.Orthogonal
public import Rigidity.Euclidean3.Geometry.Scale

@[expose] public section

/-! A polynomial path J + t (J² + I) reaches the positive cone.
Along a polynomial path through a generic placement, only countably
many parameters spoil genericity. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.Gale
variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

lemma positive_path {J : Matrix κ κ ℝ} (s : J.IsSymm) :
    ∃ D : Matrix κ κ P, D.IsSymm ∧ D.map (ev 0) = J ∧
      ∀ t : ℝ, 1 < t → (D.map (ev t)).PosSemidef := by
  let F := J * J + 1
  have fs : F.IsSymm := by
    show Fᵀ = F
    rw [show F = _ from rfl,transpose_add,transpose_mul,s.eq,transpose_one]
  let D := J.map (C : ℝ →+* P) + (X : P) • F.map (C : ℝ →+* P)
  have d (t : ℝ) : D.map (ev t) = J + t • F := by
    ext i j
    simp [D,smul_eq_mul]
    exact mul_comm _ _
  refine ⟨D,(s.map _).add ((fs.map _).smul _),by rw [d,zero_smul,add_zero],?_⟩
  intro t ht
  rw [d]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · show (J + t • F)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial]
    exact (s.add (fs.smul t)).eq
  intro x
  have nn (x : κ → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have a := nn (J *ᵥ x + x)
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (J *ᵥ x) x] at a
  have e : x ⬝ᵥ (J * J) *ᵥ x = (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
    rw [← mulVec_mulVec,dotProduct_mulVec x J,← mulVec_transpose,s.eq]
  rw [show star x = x by ext; simp,add_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,smul_eq_mul,show F = _ from rfl,add_mulVec,one_mulVec,dotProduct_add,e]
  nlinarith [nn (J *ᵥ x),nn x]

def specialize (y : Fin n → Fin 4 → P) (t : ℝ) : Config n 4 := fun i k => ev t (y i k)

lemma generic_parameter {y : Fin n → Fin 4 → P} (g : AlgebraicGeneric (specialize y 0))
    (q : P) (nz : ev 0 q ≠ 0) : ∃ t : ℝ, 1 < t ∧ ev t q ≠ 0 ∧ AlgebraicGeneric (specialize y t) := by
  letI : Countable (Four.Poly n 4) := by
    let encode : Four.Poly n 4 → ((Four.Index n 4 →₀ ℕ) →₀ ℚ) := fun P =>
      ⟨P.support, fun m => P.coeff m, fun _ => MvPolynomial.mem_support_iff⟩
    apply Function.Injective.countable (f := encode)
    intro P Q eq
    exact MvPolynomial.ext P Q fun m => DFunLike.congr_fun eq m
  let φ : Four.Poly n 4 →+* P := MvPolynomial.eval₂Hom (algebraMap ℚ P) (fun e => y e.1 e.2)
  have comm (t : ℝ) : (ev t).comp φ = Four.evaluate (specialize y t) := by
    apply MvPolynomial.ringHom_ext
    · exact fun _ => by simp [φ,Four.evaluate]
    intro i
    simp [φ,Four.evaluate,flat,specialize]
  let I := {a : Four.Poly n 4 // a ≠ 0}
  have finite (a : I) : {t : ℝ | ev t (φ a.val) = 0}.Finite := by
    apply Polynomial.finite_setOf_isRoot
    intro h
    apply (Four.eval_ne g a.val).mpr a.property
    rw [← comm,RingHom.comp_apply,h,map_zero]
  let bad := {t : ℝ | ev t q = 0} ∪ ⋃ a : I, {t : ℝ | ev t (φ a.val) = 0}
  have count : bad.Countable := (Polynomial.finite_setOf_isRoot
    (show q ≠ 0 from fun h => nz (by rw [h,map_zero]))).countable.union
      (Set.countable_iUnion fun a => (finite a).countable)
  have ex : ∃ t : ℝ, 1 < t ∧ t ∉ bad := by
    by_contra! no
    have inj : Function.Injective (fun x => 1 + Real.exp x) :=
      fun _ _ h => Real.exp_injective (add_left_cancel h)
    exact Set.not_countable_univ ((count.preimage inj).mono
      (fun x _ => no (1 + Real.exp x) (lt_add_of_pos_right _ (Real.exp_pos x))))
  obtain ⟨t,ht,h⟩ := ex
  refine ⟨t,ht,fun k => h (.inl k),?_⟩
  change Function.Injective (Four.evaluate _)
  rw [injective_iff_map_eq_zero]
  intro a z
  rw [← comm] at z
  exact by_contra fun ne => h (.inr (Set.mem_iUnion.mpr ⟨⟨a,ne⟩,z⟩))

end Rigidity.E3.Gale
