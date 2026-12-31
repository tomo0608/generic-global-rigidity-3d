module

public import Rigidity.Euclidean3.Stress.GenericStress

@[expose] public section

/-! Common maximum stress rank on the generic locus. A coordinate-field
linear projection can be chosen arbitrarily close to the identity on any
finite set of entries. Nonvanishing of a Gram determinant survives this
projection, then transports through a field isomorphism. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n}

lemma projection_nonzero (K : IntermediateField ℚ ℝ) (g : (ℝ → ℝ) → ℝ)
    (cont : Continuous g) (nz : g id ≠ 0) :
    ∃ L : ℝ →ₗ[K] K, g (fun x => (L x).val) ≠ 0 := by
  let I := Module.Free.ChooseBasisIndex K ℝ
  let B := Module.Free.chooseBasis K ℝ
  let Φ (f : I → ℝ) : ℝ → ℝ := B.constr K f
  have c : Continuous Φ := by
    apply continuous_pi
    intro x
    simp only [Φ,Module.Basis.constr_apply,Finsupp.sum]
    apply continuous_finsetSum
    intro i _
    simp only [Algebra.smul_def]
    exact continuous_const.mul (continuous_apply i)
  have h : Φ B = id := by
    have eq := B.constr_self K (LinearMap.id : ℝ →ₗ[K] ℝ)
    exact congrArg (fun f : ℝ →ₗ[K] ℝ => (f : ℝ → ℝ)) eq
  have dense : DenseRange (fun x : K => x.val) := by
    refine Dense.mono (s₁ := Set.range ((↑) : ℚ → ℝ)) ?_ Rat.denseRange_cast
    rintro _ ⟨r,rfl⟩
    exact ⟨algebraMap ℚ K r,by simp⟩
  have d := DenseRange.piMap (ι := I) (X := fun _ => K) (Y := fun _ => ℝ)
    (f := fun _ x => x.val) (fun _ => dense)
  obtain ⟨f,hf⟩ := d.exists_mem_open (isOpen_ne_fun (cont.comp c) (continuous_const (y := 0)))
    ⟨B,by simpa [Function.comp,h]⟩
  refine ⟨B.constr K f,?_⟩
  have eq : (fun x => (B.constr K f x).val) = Φ (Pi.map (fun _ (x : K) => x.val) f) := by
    funext x
    simp only [Φ,Module.Basis.constr_apply,Finsupp.sum,Pi.map]
    change (algebraMap K ℝ) _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_eq_mul,map_mul,Algebra.smul_def]
    rfl
  rw [eq]
  exact hf

lemma gram_map {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {K : Type} [Field K] (A : Matrix ι κ K) (f : K →+* ℝ) :
    ((A.map f)ᵀ * A.map f).det = f (Aᵀ * A).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
  rfl

lemma independent_transport {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (e : Coords p ≃+* Coords q) (inj : Function.Injective A.mulVec) :
    ∃ L : ℝ →ₗ[Coords p] Coords p, Function.Injective (A.map (transport e L)).mulVec := by
  let g (f : ℝ → ℝ) := ((A.map f)ᵀ * A.map f).det
  have c : Continuous (fun f : ℝ → ℝ => A.map f) :=
    continuous_matrix (fun i j => continuous_apply (A i j))
  have cg : Continuous g := (c.matrix_transpose.matrix_mul c).matrix_det
  obtain ⟨L,h⟩ := projection_nonzero (Coords p) g cg ((Four.gram_inj A).mpr inj)
  let B := A.map L
  let f : Coords p →+* ℝ := (algebraMap (Coords q) ℝ).comp e.toRingHom
  have nz : (Bᵀ * B).det ≠ 0 := by
    intro hz
    apply h
    change ((B.map (algebraMap (Coords p) ℝ))ᵀ * B.map (algebraMap (Coords p) ℝ)).det = 0
    rw [gram_map,hz,map_zero]
  refine ⟨L,(Four.gram_inj _).mp ?_⟩
  change ((B.map f)ᵀ * B.map f).det ≠ 0
  rw [gram_map]
  exact fun hz => nz (f.injective (hz.trans (map_zero f).symm))

theorem rank_transport (M : StressMatrix n) (e : Coords p ≃+* Coords q) :
    ∃ L : ℝ →ₗ[Coords p] Coords p, M.rank ≤ (M.map (transport e L)).rank := by
  obtain ⟨κ,a,inj,sp,ind⟩ := exists_linearIndependent' ℝ M.col
  letI : Fintype κ := Fintype.ofInjective a inj
  let A := M.submatrix id a
  have hi : Function.Injective A.mulVec := Matrix.mulVec_injective_iff.mpr ind
  obtain ⟨L,hL⟩ := independent_transport A e hi
  let N := M.map (transport e L)
  have li : LinearIndependent ℝ (N.col ∘ a) := Matrix.mulVec_injective_iff.mp hL
  refine ⟨L,?_⟩
  rw [← Matrix.finrank_span_range_col,← sp,finrank_span_eq_card ind,← finrank_span_eq_card li,
    ← Matrix.finrank_span_range_col]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a N.col))


theorem Stress.rank_bound (s : Stress G V p M) (hp : AlgebraicGeneric p) (size : 4 ≤ V.card) :
    M.rank ≤ V.card - 4 := by
  have inc : LinearMap.range (affineMap V p) ≤ LinearMap.ker M.mulVecLin := by
    intro x hx
    exact LinearMap.mem_ker.mpr ((affine_range.mp hx).shared M s)
  have lo := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj (affine_inj hp size)] at lo
  simp only [AffParams,Point,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
    Fintype.card_fin,Fintype.card_coe,card_compl] at lo
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi,Fintype.card_fin] at h
  omega

theorem MaxStress.generic (maximal : MaxStress G V p) (hp : AlgebraicGeneric p)
    (hq : AlgebraicGeneric q) (size : 4 ≤ V.card) : MaxStress G V q := by
  obtain ⟨e,coords⟩ := coord_equiv hp hq
  obtain ⟨M,s,r⟩ := maximal
  obtain ⟨L,h⟩ := rank_transport M e
  have st := s.transport_eq e coords L
  exact ⟨_,st,le_antisymm (st.rank_bound hq size) (r.symm.le.trans h)⟩

theorem ghtRank_of_cgt (cgt : Source.cgt210) : Source.ghtRank := by
  intro n G V size p hp
  refine ⟨fun hg => ?_,max_stress_sufficient hp size⟩
  obtain ⟨q,hq,M,st,_,r⟩ := generic_psd cgt size hg
  exact MaxStress.generic (show MaxStress G V q from ⟨M,st,r⟩) hq hp (by omega)

end Rigidity.E3
