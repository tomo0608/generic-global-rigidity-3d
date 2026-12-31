module

public import Rigidity.Euclidean3.Covers.Shared

@[expose] public section

/-! Transport across two generic real placements. Evaluation identifies the
rational function fields. A linear functional on the reals over either field
is enough for stresses and shared-kernel vectors, because the equations
are separately linear. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {x : Fin n → ℝ}

abbrev Coords (p : Config n 3) := IntermediateField.adjoin ℚ (Set.range (flat p))

lemma coord_mem (p : Config n 3) (i : Fin n) (k : Fin 3) : p i k ∈ Coords p :=
  IntermediateField.subset_adjoin _ _ ⟨(i,k),rfl⟩

def coord (p : Config n 3) (i : Fin n) (k : Fin 3) : Coords p := ⟨p i k,coord_mem p i k⟩

theorem coord_equiv (hp : AlgebraicGeneric p) (hq : AlgebraicGeneric q) :
    ∃ e : Coords p ≃+* Coords q, ∀ i k, e (coord p i k) = coord q i k := by
  let R := MvPolynomial (Fin n × Fin 3) ℚ
  letI : Algebra ℚ (FractionRing R) := OreLocalization.instAlgebra
    (R := R) (S := nonZeroDivisors _)
  unfold AlgebraicGeneric at hp hq
  let a := hp.aevalEquivField.toRingEquiv
  let b := hq.aevalEquivField.toRingEquiv
  refine ⟨a.symm.trans b,fun i k => ?_⟩
  let v := algebraMap R (FractionRing R) (MvPolynomial.X (i,k))
  have l : a v = coord p i k := Subtype.ext
    ((hp.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X (i,k))).trans (MvPolynomial.aeval_X _ _))
  have r : b v = coord q i k := Subtype.ext
    ((hq.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X (i,k))).trans (MvPolynomial.aeval_X _ _))
  rw [← l, RingEquiv.trans_apply,RingEquiv.symm_apply_apply,r]

lemma separate (K : IntermediateField ℚ ℝ) {a : ℝ} (nz : a ≠ 0) :
    ∃ L : ℝ →ₗ[K] K, L a = 1 := by
  let f : K →ₗ[K] ℝ := (LinearMap.id : K →ₗ[K] K).smulRight a
  have inj : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x h
    change x • a = 0 at h
    exact (smul_eq_zero.mp h).resolve_right nz
  obtain ⟨L,eq⟩ := LinearMap.exists_leftInverse_of_injective f inj
  exact ⟨L,by simpa [f] using LinearMap.congr_fun eq 1⟩

def transport (e : Coords p ≃+* Coords q) (L : ℝ →ₗ[Coords p] Coords p) : ℝ →+ ℝ :=
  (Coords q).val.toRingHom.toAddMonoidHom.comp (e.toAddMonoidHom.comp L.toAddMonoidHom)

lemma transport_mul (e : Coords p ≃+* Coords q) (L : ℝ →ₗ[Coords p] Coords p)
    (a : ℝ) (b : Coords p) : transport e L (a * b.val) = transport e L a * (e b).val := by
  rw [mul_comm,show b.val * a = b • a from (Algebra.smul_def b a).symm]
  change (e (L (b • a))).val = (e (L a)).val * (e b).val
  rw [map_smul,smul_eq_mul,map_mul,mul_comm]
  rfl

theorem Stress.transport_eq (s : Stress G V p M) (e : Coords p ≃+* Coords q)
    (coords : ∀ i k, e (coord p i k) = coord q i k) (L : ℝ →ₗ[Coords p] Coords p) :
    Stress G V q (M.map (transport e L)) := by
  constructor
  · ext i j
    simp only [transpose_apply,Matrix.map_apply,s.symm.apply i j]
  · intro i j nz
    exact s.support i j (fun h => nz (by simp [h]))
  · funext i
    simpa [mulVec,dotProduct] using congrArg (transport e L) (congrFun s.constant i)
  intro k
  funext i
  have h (j) : transport e L (M i j * p j k) = transport e L (M i j) * q j k := by
    simpa only [coords] using! transport_mul e L (M i j) (coord p j k)
  have z := congrArg (transport e L) (congrFun (s.coordinate k) i)
  simpa only [mulVec,dotProduct,map_sum,h,Pi.zero_apply,map_zero,Matrix.map_apply] using z

theorem SharedKernel.transport_eq (s : SharedKernel G V q x) (e : Coords p ≃+* Coords q)
    (coords : ∀ i k, e (coord p i k) = coord q i k) (J : ℝ →ₗ[Coords q] Coords q) :
    SharedKernel G V p (fun i => transport e.symm J (x i)) := by
  intro M stress
  funext i
  by_contra bad
  obtain ⟨L,hL⟩ := separate (Coords p) bad
  have z := s _ (stress.transport_eq e coords L)
  have h : transport e L ((M *ᵥ (fun j => transport e.symm J (x j))) i) = 0 := by
    simp only [mulVec,dotProduct,map_sum]
    have term (j) : transport e L (M i j * transport e.symm J (x j)) =
        (J (x j) * e (L (M i j))).val := by
      change transport e L (M i j * (e.symm (J (x j))).val) = _
      rw [transport_mul e L (M i j) (e.symm (J (x j))),RingEquiv.apply_symm_apply,mul_comm]
      rfl
    simp_rw [term]
    have a := congrArg J (congrFun z i)
    simp only [mulVec,dotProduct,Matrix.map_apply,map_sum,Pi.zero_apply,map_zero] at a
    have t (j) : J (transport e L (M i j) * x j) = J (x j) * e (L (M i j)) := by
      change J ((e (L (M i j))).val * x j) = _
      rw [← show (e (L (M i j))) • x j = (e (L (M i j))).val * x j from Algebra.smul_def _ _,
        map_smul,smul_eq_mul,mul_comm]
    simp_rw [t] at a
    simpa using congrArg (algebraMap (Coords q) ℝ) a
  change (e (L _)).val = 0 at h
  rw [hL,map_one] at h
  exact one_ne_zero h


theorem MinimalShared.generic (s : MinimalShared G V p) (hp : AlgebraicGeneric p)
    (hq : AlgebraicGeneric q) (size : 4 ≤ V.card) : MinimalShared G V q := by
  obtain ⟨e,coords⟩ := coord_equiv hp hq
  obtain ⟨W,sub,sz⟩ := exists_subset_card_eq size
  intro x sh
  obtain ⟨c,u,fit⟩ := affine_interpolate hq sz x
  let y : Fin n → ℝ := fun i => c + q i ⬝ᵥ u
  have aff : AffineValues V q y := ⟨c,u,fun _ _ => rfl⟩
  have shared : SharedKernel G V q (x - y) := by
    intro M st
    rw [mulVec_sub,sh M st,aff.shared M st,sub_zero]
  refine ⟨c,u,?_⟩
  intro i hi
  by_contra bad
  have nz : (x - y) i ≠ 0 := sub_ne_zero.mpr bad
  obtain ⟨J,hJ⟩ := separate (Coords q) nz
  have van (j) (hj : j ∈ W) : transport e.symm J ((x - y) j) = 0 := by
    rw [Pi.sub_apply,show x j = y j from fit j hj,sub_self,map_zero]
  have k := affine_vanish hp sub sz.ge (s _ (shared.transport_eq e coords J)) van i hi
  change (e.symm (J ((x - y) i))).val = 0 at k
  rw [hJ,map_one] at k
  exact one_ne_zero k

theorem shared_sufficient : SharedSufficiency := by
  intro n G V size p hp h
  exact shared_all_sufficient size (fun _ hq => MinimalShared.generic h hp hq (by omega))

theorem max_stress_sufficient (hp : AlgebraicGeneric p) (size : 5 ≤ V.card)
    (m : MaxStress G V p) : GGR G V :=
  shared_sufficient G V size p hp (fun _ => (m.shared_iff hp (by omega)).mp)

theorem ght44_of_cgt (cgt : Source.cgt210) : Source.ght44 := by
  intro n G V size p hp
  refine ⟨fun hg => ?_,shared_sufficient G V size p hp⟩
  obtain ⟨q,hq,M,st,_,r⟩ := generic_psd cgt size hg
  have max : MaxStress G V q := ⟨M,st,r⟩
  exact MinimalShared.generic (fun _ => (max.shared_iff hq (by omega)).mp) hq hp (by omega)

end Rigidity.E3
