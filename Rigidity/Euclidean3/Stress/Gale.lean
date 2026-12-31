module

public import Rigidity.Euclidean3.LocalRigidity.RankTransfer

@[expose] public section

/-! Factor a maximal stress using a basis of its column space.
Every collection of at most |V| - 4 active rows is independent. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Gale
variable {n : ℕ} {G : Graph n} {V U : Finset (Fin n)} {M : StressMatrix n} {p : Config n 3}
  {ι κ : Type} [Fintype ι] [Fintype κ]

lemma left_inv [DecidableEq κ] {A : Matrix ι κ ℝ} (h : Function.Injective A.mulVec) :
    ∃ B : Matrix κ ι ℝ, B * A = 1 := by
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  exact ⟨Matrix.toLin'.symm g,Matrix.toLin'.injective
    (by rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,hg,Matrix.toLin'_one])⟩

lemma right_inv [DecidableEq ι] {A : Matrix ι κ ℝ} (h : Function.Injective Aᵀ.mulVec) :
    ∃ B : Matrix κ ι ℝ, A * B = 1 := by
  obtain ⟨B,e⟩ := left_inv h
  exact ⟨Bᵀ,by simpa using congrArg Matrix.transpose e⟩

theorem factor (s : Stress G V p M) :
    ∃ (κ : Type) (_ : Fintype κ) (Z : Matrix (Fin n) κ ℝ) (J : Matrix κ κ ℝ),
      Function.Injective Z.mulVec ∧ J.IsSymm ∧ Z * J * Zᵀ = M ∧
      (∀ i ∉ V, Z i = 0) ∧ (∀ x, M *ᵥ x = 0 → Zᵀ *ᵥ x = 0) := by
  obtain ⟨κ,a,inj,sp,ind⟩ := exists_linearIndependent' ℝ M.col
  letI : Fintype κ := Fintype.ofInjective a inj
  let Z := M.submatrix id a
  have hi : Function.Injective Z.mulVec := Matrix.mulVec_injective_iff.mpr ind
  obtain ⟨B,hb⟩ := left_inv hi
  have act : Z * B * M = M := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have m : M *ᵥ Pi.single i 1 ∈ LinearMap.range Z.mulVecLin := by
      rw [range_mulVecLin]
      change _ ∈ Submodule.span ℝ (Set.range (M.col ∘ a))
      rw [sp,← range_mulVecLin]
      exact LinearMap.mem_range_self M.mulVecLin _
    obtain ⟨x,hx⟩ := m
    rw [← mulVec_mulVec,← hx,Matrix.mulVecLin_apply,mulVec_mulVec,Matrix.mul_assoc,hb,
      Matrix.mul_one]
  have back : M * (Z * B)ᵀ = M := by
    simpa only [transpose_mul (Z * B) M,s.symm.eq] using congrArg Matrix.transpose act
  refine ⟨κ,inferInstance,Z,B * M * Bᵀ,hi,?_,?_,?_,?_⟩
  · show (B * M * Bᵀ)ᵀ = _
    rw [transpose_mul,transpose_mul,transpose_transpose,s.symm.eq,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,act,Matrix.mul_assoc,← transpose_mul,back]
  · intro i out
    funext j
    exact by_contra fun nz => out (s.support i (a j) nz).1
  intro x h
  funext i
  have k := congrFun h (a i)
  change (∑ j, M j (a i) * x j) = 0
  simp_rw [s.symm.apply (a i) _]
  exact k


lemma row_independent (s : Stress G V p M) (hp : AlgebraicGeneric p)
    (r : M.rank = V.card - 4) (us : U ⊆ V) (large : 4 ≤ (V \ U).card) :
    Function.Injective ((M.submatrix (fun i : U => i.val) id)ᵀ).mulVec := by
  rw [transpose_submatrix,s.symm.eq]
  let f : U → Fin n := Subtype.val
  let R := (1 : StressMatrix n).submatrix id f
  have proj (x : U → ℝ) (i) : (R *ᵥ x) i = ∑ j : U, if i = j.val then x j else 0 := by
    simp [R,f,mulVec,dotProduct,Matrix.one_apply]
  have inside (x : U → ℝ) (j : U) : (R *ᵥ x) j.val = x j := by
    rw [proj]
    simp [Subtype.val_inj]
  have eq : M.submatrix id f = M * R := (mul_submatrix_one (Equiv.refl _) f M).symm
  have ge := large.trans (card_le_card (show V \ U ⊆ V from sdiff_subset))
  intro x y h
  change (M.submatrix id f) *ᵥ x = (M.submatrix id f) *ᵥ y at h
  rw [eq,← mulVec_mulVec,← mulVec_mulVec] at h
  have aff : AffineValues V p (R *ᵥ x - R *ᵥ y) := by
    rw [← affine_range,← s.kernel_eq hp ge r,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,h,sub_self]
  have z (i) (hi : i ∈ V \ U) : (R *ᵥ x - R *ᵥ y) i = 0 := by
    have l (j : U) : i ≠ j.val := fun e => (mem_sdiff.mp hi).2 (e.symm ▸ j.property)
    simp [proj,l]
  funext j
  simpa only [Pi.sub_apply,inside,sub_eq_zero] using
    affine_vanish hp sdiff_subset large aff z _ (us j.property)

lemma row_inverse (s : Stress G V p M) (hp : AlgebraicGeneric p)
    (r : M.rank = V.card - 4) (us : U ⊆ V) (large : 4 ≤ (V \ U).card)
    {Z B : Matrix (Fin n) κ ℝ} (e : B * Zᵀ = M) :
    ∃ R : Matrix κ U ℝ, B.submatrix (fun i : U => i.val) id * R = 1 := by
  obtain ⟨C,h⟩ := right_inv (row_independent s hp r us large)
  refine ⟨Zᵀ * C,?_⟩
  rw [← e,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id,Matrix.mul_assoc] at h
  exact h

end Rigidity.E3.Gale
