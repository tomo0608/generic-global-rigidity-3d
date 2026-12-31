module

public import Rigidity.Euclidean3.FivePoints.FiveProofResidual

@[expose] public section

/-! Varying the centre of an external five-star. The first derivatives
of the two extension tests are dependent. On tangent directions the
variation extends, so a second derivative gives a linear factor. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {L : Config n 4 →ₗ[ℝ] Mat4}

structure Variation (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) (v w : Fin n)
    (L : Config n 4 →ₗ[ℝ] Mat4) (q : Config n 4) (x : Point 4)
    (R : Rule) (r : Config n 4) : Prop where
  motion : Motion (restrict G (V.erase v)) p r
  aff : AffineOn S p r
  diff : ∀ i, i ≠ v → R.vec (p i) 0
  rate : ∀ i, i ≠ v → R.vec (q i) (r i)
  db : R.vec (residual p w L q) (residual p w L r)
  dc : R.vec (polar (L q) (p v)) (polar (L q) x + polar (L r) (p v))
  one : first p v w L r + x ⬝ᵥ residual p w L q = 0
  two : second p v L r + x ⬝ᵥ polar (L q) (p v) = 0

variable (s : Star G V S p v w L)
include s

lemma varied (m : Motion (restrict G V) p q) (x : Point 4) :
    ∃ R r, Variation G V S p v w L q x R r := by
  obtain ⟨M,g⟩ := s.aff.1 _ m
  obtain ⟨R,dq,dA,dM,da,dm,dv,dp,dr⟩ := two_rules s.hp v x q (L q) M
  let r := Function.update dq v 0
  have no : v ∉ (nbr G V v).erase w :=
    fun h => notMem_erase _ _ (nbr_subset (mem_erase.mp h).2)
  have eq : L r = dA := fits_eq s.hp s.four.ge (s.fit r)
    (derivative_fits (s.fit q) no dp dr da)
  subst dA
  have d (i) (ne : i ≠ v) : R.vec (q i) (r i) := by simpa [r,ne] using dr i
  have db : R.vec (residual p w L q) (residual p w L r) := by
    have u := Rule.mv da (dp w s.ne)
    rw [mulVec_zero,zero_add] at u
    exact fun k => R.sub (d w s.ne k) (u k)
  have dQ : R.mat (L q + (L q)ᵀ) (L r + (L r)ᵀ) :=
    fun i j => R.add (da i j) (da j i)
  obtain ⟨a,b⟩ := s.zero_tests m
  exact ⟨R,r,derivative_delete (restrict_motion m _) dp dr,
    ⟨dM,derivative_fits g s.out dp dr dm⟩,dp,d,db,Rule.mv dQ dv,
    Rule.eqZero (Rule.dot dv db) a,diff_quad da dv b⟩

lemma transversal (m : Motion (restrict G V) p q) (nz : residual p w L q ≠ 0) :
    ∃ R r, Variation G V S p v w L q (residual p w L q) R r ∧ first p v w L r ≠ 0 := by
  obtain ⟨R,r,h⟩ := s.varied m (residual p w L q)
  refine ⟨R,r,h,fun e => nz ?_⟩
  have z := h.one
  rw [e,zero_add] at z
  exact Four.dot_self_zero z

lemma proportional (m : Motion (restrict G V) p q) (nz : residual p w L q ≠ 0) :
    ∃ t : ℝ, polar (L q) (p v) = t • residual p w L q := by
  obtain ⟨_,r,u,k⟩ := s.transversal m nz
  refine ⟨second p v L r / first p v w L r,?_⟩
  funext i
  obtain ⟨_,d,h⟩ := s.varied m (Pi.single i 1)
  have a := s.test_ratio u.motion u.aff k h.motion h.aff
  have b := h.one
  have c := h.two
  rw [single_dotProduct,one_mul] at b c
  rw [Pi.smul_apply,smul_eq_mul]
  field_simp at a ⊢
  linear_combination first p v w L r * c - second p v L r * b - a

lemma tangent_test (m : Motion (restrict G V) p q) (nz : residual p w L q ≠ 0)
    (nt : ¬ TrivialOn S p q)
    (mr : Motion (restrict G (V.erase v)) p r) (ar : AffineOn S p r) (k : first p v w L r = 0) :
    ∃ t : ℝ, residual p w L r = t • residual p w L q ∧
      polar (L r) (p v) = t • polar (L q) (p v) := by
  obtain ⟨_,_,h,nz'⟩ := s.transversal m nz
  have z := s.first_controls h.motion h.aff nz' mr ar k
  obtain ⟨t,K,sk,f⟩ := s.unimotion s.hp m nt (s.extend_both mr k z)
  have g (i) (hi : i ∈ nbr G V v) : (r - t • q) i = K *ᵥ p i := by
    simpa only [Pi.sub_apply,Function.update_of_ne (mem_erase.mp (nbr_subset hi)).1]
      using f i (mem_filter.mp hi).1
  have eq : L (r - t • q) = K := fits_eq s.hp s.four.ge (s.fit _)
    (fun i hi => g i (mem_erase.mp hi).2)
  refine ⟨t,?_,?_⟩
  · apply sub_eq_zero.mp
    rw [← map_smul,← map_sub]
    change (r - t • q) w - L (r - t • q) *ᵥ p w = 0
    rw [eq,g w s.hw,sub_self]
  rw [map_sub,map_smul] at eq
  have a : L r = K + t • L q := sub_eq_iff_eq_add.mp eq
  simp only [polar,a,transpose_add,transpose_smul,sk,add_mulVec,smul_mulVec,
    neg_mulVec,smul_add]
  abel

omit s in
lemma proportional_diff {R : Rule} {b c y : Point 4} {t : ℝ}
    (db : R.vec b (t • b)) (dc : R.vec c (y + t • c)) (h : ∃ k : ℝ, c = k • b)
    (nz : b ≠ 0) (x : Point 4) (z : x ⬝ᵥ b = 0) : x ⬝ᵥ y = 0 := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  change b j ≠ 0 at hj
  have eq : b j • y = y j • b := by
    funext i
    have a := R.mul (dc i) (db j)
    have e : (k • b) i * b j = (k • b) j * b i := by simp [mul_assoc,mul_comm,mul_left_comm]
    rw [e] at a
    have f := R.unique a (R.mul (dc j) (db i))
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply] at f ⊢
    linear_combination f
  have a := congrArg (fun u => x ⬝ᵥ u) eq
  simp only [dotProduct_smul,smul_eq_mul,z,mul_zero] at a
  exact (mul_eq_zero.mp a).resolve_left hj

lemma on_plane (m : Motion (restrict G V) p q) (nz : residual p w L q ≠ 0)
    (nt : ¬ TrivialOn S p q) (x : Point 4) (z : x ⬝ᵥ residual p w L q = 0) :
    quadratic (L q) x = 0 := by
  obtain ⟨R,r,h⟩ := s.varied m x
  obtain ⟨t,b,d⟩ := s.tangent_test m nz nt h.motion h.aff (by simpa only [z,add_zero] using h.one)
  have db := h.db
  have dc := h.dc
  rw [b] at db
  rw [d] at dc
  have e := proportional_diff db dc (s.proportional m nz) nz x z
  rw [polar_eval] at e
  unfold quadratic
  linarith

end Rigidity.E3.FiveProof.Star
