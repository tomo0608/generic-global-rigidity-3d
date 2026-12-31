module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorCorrection

@[expose] public section

/-! The rank of a cofactor system, including auxiliary copies of
labels, can only drop when specializing a generic placement. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {p : Config n 2}

abbrev Slot (n : ℕ) := Bool × Fin n × Fin 3

def unflat (n : ℕ) : (Slot n → ℝ) ≃ₗ[ℝ] Double n where
  toFun u b i k := u (b,i,k)
  invFun u t := u t.1 t.2.1 t.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def formalLinks (E : Finset (Link n)) : Matrix E (Slot n) (Four.Poly n 2) :=
  Matrix.of fun e t => ∑ k : Fin 3, symbol e.val.2.1 e.val.2.2 k *
    ((if (e.val.1,e.val.2.1,k) = t then 1 else 0) - (if (false,e.val.2.2,k) = t then 1 else 0))

lemma links_rank (E : Finset (Link n)) (p : Config n 2) :
    finrank ℝ (LinearMap.range (linkMap E p)) = ((formalLinks E).map (Four.evaluate p)).rank := by
  have h : (formalLinks E).map (Four.evaluate p) =
      LinearMap.toMatrix' ((linkMap E p).comp (unflat n).toLinearMap) := by
    ext e t
    simp only [Matrix.map_apply,formalLinks,Matrix.of_apply,map_sum,map_mul,map_sub,
      apply_ite (Four.evaluate p),map_one,map_zero,symbol_eval,LinearMap.toMatrix'_apply]
    simp [linkMap,unflat,dotProduct,Pi.single_apply]
  rw [h,← Matrix.finrank_range_mulVecLin,← Matrix.toLin'_apply',Matrix.toLin'_toMatrix',
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (unflat n).surjective)]

lemma links_max (hp : AlgebraicGeneric p) (q : Config n 2) (E : Finset (Link n)) :
    finrank ℝ (LinearMap.range (linkMap E q)) ≤ finrank ℝ (LinearMap.range (linkMap E p)) := by
  rw [links_rank,links_rank]
  let M (x : Config n 2) := (formalLinks E).map (Four.evaluate x)
  obtain ⟨κ,a,inj,sp,ind⟩ := exists_linearIndependent' ℝ (M q).col
  letI : Fintype κ := Fintype.ofInjective a inj
  let B := (formalLinks E).submatrix id a
  have eval (x : Config n 2) : Four.evaluate x (Bᵀ * B).det =
      (((M x).submatrix id a)ᵀ * (M x).submatrix id a).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map]
    rfl
  have nz : Four.evaluate q (Bᵀ * B).det ≠ 0 := by
    rw [eval]
    exact (Four.gram_inj _).mpr (Matrix.mulVec_injective_iff.mpr ind)
  have h : Four.evaluate p (Bᵀ * B).det ≠ 0 :=
    (Four.eval_ne hp _).mpr (fun eq => nz (by rw [eq,map_zero]))
  rw [eval] at h
  have li : LinearIndependent ℝ ((M p).col ∘ a) :=
    Matrix.mulVec_injective_iff.mp ((Four.gram_inj _).mp h)
  change (M q).rank ≤ (M p).rank
  rw [← Matrix.finrank_span_range_col,← sp,finrank_span_eq_card ind,← finrank_span_eq_card li,
    ← Matrix.finrank_span_range_col]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

lemma map_null {A B : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] (W : Submodule ℝ A) (f : A →ₗ[ℝ] B) :
    finrank ℝ (W.map f) + finrank ℝ (W ⊓ LinearMap.ker f : Submodule ℝ A) = finrank ℝ W := by
  let K := LinearMap.ker (f.domRestrict W)
  have eq : K.map W.subtype = W ⊓ LinearMap.ker f := by
    ext a
    exact ⟨fun ⟨x,h,e⟩ => e ▸ (show x.val ∈ W ⊓ LinearMap.ker f from ⟨x.property,h⟩),
      fun h => ⟨⟨a,h.1⟩,h.2,rfl⟩⟩
  rw [← eq,← (K.equivMapOfInjective W.subtype W.subtype_injective).finrank_eq,
    ← LinearMap.range_domRestrict]
  exact (f.domRestrict W).finrank_range_add_finrank_ker

end Rigidity.E3.Cofactor
