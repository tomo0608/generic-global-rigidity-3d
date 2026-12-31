module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicMoving

@[expose] public section

/-! The common linear factor of the neighbour quadratics, following
JT Lemma 4.2. Nontrivial extendible motions provide the independent
residual directions without reindexing the restricted motion space. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cyclic.Moving
open FiveProof FiveProof.Star
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q r : Config n 4}
  {v w : Fin n} {L : Config n 4 →ₗ[ℝ] Mat4}
  (s : Moving G V v p)
  (hw : w ∈ nbr G V v) (fit : ∀ t, Fits ((nbr G V v).erase w) p t (L t))
include s hw fit

lemma residual_ne (jt : Source.jt44) (m : Motion (restrict G (V.erase v)) p q)
    (nt : ¬ TrivialOn (nbr G V v) p q) : residual p w L q ≠ 0 := by
  intro z
  have aff (r) (h : residual p w L r = 0) : Fits (nbr G V v) p r (L r) := by
    intro i hi
    by_cases e : i = w
    · subst i; exact sub_eq_zero.mp h
    exact fit _ _ (mem_erase.mpr ⟨e,hi⟩)
  apply s.nonaffine jt
  intro r mr
  by_cases nz : residual p w L r = 0
  · exact ⟨_,aff r nz⟩
  apply False.elim
  apply nt
  refine ⟨_,skew_of_quadratic (Five.vanish_on_dense _ nz _ ?_),aff q z⟩
  intro y ne
  have h := dependent s.red s.hv s.hp hw fit m mr y
  rw [z,dotProduct_zero,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right ne

lemma on_plane (jt : Source.jt44) (m : Motion (restrict G (V.erase v)) p q)
    (nz : residual p w L q ≠ 0)
    (y : Point 4) (hy : y ⬝ᵥ residual p w L q = 0) : quadratic (L q) y = 0 := by
  let b := residual p w L q
  have bn : b ⬝ᵥ b ≠ 0 := fun e => nz (Four.dot_self_zero e)
  obtain ⟨a,ha,ne⟩ := (dense_update s.hp v).exists_mem_open
    (isOpen_ne_fun (dot_cont b) (continuous_const (y := 0))) ⟨b,bn⟩
  change a ⬝ᵥ b ≠ 0 at ne
  obtain ⟨r,mr,nt,x,z,e⟩ := s.move a ha
  have ar : a ⬝ᵥ residual p w L r = 0 := five_test s.red s.hv hw ha mr (fit r) (by
    rw [centre s.hp (s.four hw).ge (fit r) (fun i hi => e i (mem_erase.mp hi).2),
      polar_flip,neg_eq_zero] at z
    exact z)
  let u := (a ⬝ᵥ b)⁻¹ • a
  have one : u ⬝ᵥ b = 1 := by rw [show u = _ from rfl,smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ ne]
  have zero : u ⬝ᵥ residual p w L r = 0 := by rw [show u = _ from rfl,smul_dotProduct,ar,smul_zero]
  obtain ⟨d,dq,dr⟩ := Five.annihilator _ _ _ one zero (s.residual_ne hw fit jt mr nt)
  have van (t : Point 4) (hq : t ⬝ᵥ b = 0) (hr : t ⬝ᵥ residual p w L r ≠ 0) :
      quadratic (L q) t = 0 := by
    have h := dependent s.red s.hv s.hp hw fit m mr t
    rw [show t ⬝ᵥ residual p w L q = 0 from hq,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hr
  change y ⬝ᵥ b = 0 at hy
  by_cases h : y ⬝ᵥ residual p w L r = 0
  · have a := van (y+d) (by rw [add_dotProduct,hy,dq,add_zero])
      (by rw [add_dotProduct,h,zero_add]; exact dr)
    have c := van (y-d) (by rw [sub_dotProduct,hy,dq,sub_zero])
      (by rw [sub_dotProduct,h,zero_sub]; exact neg_ne_zero.mpr dr)
    have k := van d dq dr
    simp only [quadratic,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
      dotProduct_sub] at a c k ⊢
    linarith
  exact van _ hy h

lemma decomposition (jt : Source.jt44) :
    ∃ t : Fin n → ℝ, ((nbr G V v).filter fun i => t i ≠ 0).card ≤ 2 ∧
      ∀ r, Motion (restrict G (V.erase v)) p r → ∃ K : Mat4, Kᵀ = -K ∧
        ∀ i ∈ nbr G V v, r i = K *ᵥ p i + t i • residual p w L r := by
  obtain ⟨q,m,nt,x,z,e⟩ := s.nontrivial
  have nz := s.residual_ne hw fit jt m nt
  let b := residual p w L q
  let a := (b ⬝ᵥ b)⁻¹ • b
  have one : a ⬝ᵥ b = 1 := by
    rw [show a = _ from rfl,smul_dotProduct,smul_eq_mul,
      inv_mul_cancel₀ (show b ⬝ᵥ b ≠ 0 from fun h => nz (Four.dot_self_zero h))]
  obtain ⟨d,hd⟩ := Five.factor (L q) b a one (s.on_plane hw fit jt m nz)
  let t : Fin n → ℝ := fun i => if i = w then d ⬝ᵥ p i + 1 else d ⬝ᵥ p i
  have dec (r) (mr : Motion (restrict G (V.erase v)) p r) :
      ∃ K : Mat4, Kᵀ = -K ∧ ∀ i ∈ nbr G V v, r i = K *ᵥ p i + t i • residual p w L r := by
    refine ⟨L r - vecMulVec (residual p w L r) d,skew_of_quadratic ?_,?_⟩
    · apply Five.vanish_on_dense _ nz
      intro y ne
      have rel := dependent s.red s.hv s.hp hw fit mr m y
      rw [hd] at rel
      rw [quadratic,sub_mulVec,Five.outer_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      apply mul_right_cancel₀ ne
      unfold quadratic at rel
      unfold b at rel
      linear_combination rel
    intro i hi
    rw [sub_mulVec,Five.outer_apply]
    by_cases iw : i = w
    · subst i
      simp only [t,if_true,add_smul,one_smul]
      change r w = L r *ᵥ p w - _ + (_ + (r w - L r *ᵥ p w))
      abel
    simp only [t,if_neg iw,sub_add_cancel]
    exact fit _ _ (mem_erase.mpr ⟨iw,hi⟩)
  refine ⟨t,?_,dec⟩
  obtain ⟨K,sk,f⟩ := dec _ m
  let T := (nbr G V v).filter fun i => t i ≠ 0
  have no : v ∉ T := fun h => notMem_erase _ _ (nbr_subset (mem_filter.mp h).1)
  by_contra! large
  change 2 < T.card at large
  apply nz
  apply orthogonal_four s.hp (show 4 ≤ (insert v T).card by rw [card_insert_of_notMem no]; omega)
  intro i hi
  rcases mem_insert.mp hi with rfl | u
  · apply five_test s.red s.hv hw (by rw [Function.update_eq_self]; exact s.hp) m (fit q)
    rw [centre s.hp (s.four hw).ge (fit q) (fun j hj => e j (mem_erase.mp hj).2),
      polar_flip,neg_eq_zero] at z
    exact z
  obtain ⟨mem,ne⟩ := mem_filter.mp u
  have h := m.1 i
  rw [f i mem,dotProduct_add,skew_diag sk,zero_add,dotProduct_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ne

end Rigidity.E3.Cyclic.Moving
