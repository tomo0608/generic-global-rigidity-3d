module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadCount
public import Rigidity.Euclidean3.FivePoints.FiveProofVariation

@[expose] public section

/-! JT Section 6. Variation of the centre gives the alternatives of JT
Lemma 4.2 directly for the restriction to a degree-five neighbourhood. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n}
open FiveProof.Star

structure Star (F : Form n) (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) (v w : Fin n)
    (L : Config n 4 →ₗ[ℝ] Mat4) : Prop extends Minimal G V S p where
  marked : Mark F G V S p
  hp : AlgebraicGeneric p
  hv : v ∈ V
  out : v ∉ S
  degreeFive : (nbr G V v).card = 5
  hw : w ∈ nbr G V v
  fit : ∀ q, Fits ((nbr G V v).erase w) p q (L q)

namespace Star
variable {L : Config n 4 →ₗ[ℝ] Mat4} (s : Star F G V S p v w L)
include s

lemma four : ((nbr G V v).erase w).card = 4 := by
  rw [card_erase_of_mem s.hw,s.degreeFive]

lemma ne : w ≠ v := (mem_erase.mp (nbr_subset s.hw)).1

lemma adj : (restrict G V).Adj v w := ⟨s.hv,mem_filter.mp s.hw⟩

lemma extend_both (m : Motion (restrict G (V.erase v)) p q)
    (a : first p v w L q = 0) (b : second p v L q = 0) :
    Motion (restrict G V) p (Function.update q v (-((L q)ᵀ *ᵥ p v))) := by
  apply update_motion m
  · rw [polar_flip,neg_eq_zero]; exact b
  intro i hi
  rw [polar_flip]
  by_cases e : i = w
  · subst i
    change p v ⬝ᵥ (q w - L q *ᵥ p w) = 0 at a
    rw [dotProduct_sub] at a
    linarith
  rw [s.fit q i (mem_erase.mpr ⟨e,hi⟩),neg_add_cancel]

lemma zero_tests (m : Motion (restrict G V) p q) :
    first p v w L q = 0 ∧ second p v L q = 0 := by
  have op := opposite s.hp s.four.ge (s.fit q) (i := v)
    (fun i hi => m.2 v i ⟨s.hv,mem_filter.mp (mem_erase.mp hi).2⟩)
  have a := m.2 v w s.adj
  have b := m.1 v
  rw [sigma,op,polar_flip] at a
  rw [op,polar_flip,neg_eq_zero] at b
  refine ⟨?_,b⟩
  change p v ⬝ᵥ (q w - L q *ᵥ p w) = 0
  rwa [dotProduct_sub,sub_eq_add_neg]

lemma fail_zero {H : Graph n} (le : G ≤ H)
    (incl : ∀ q, Motion (restrict G V) p q → Motion (restrict H (V.erase v)) p q)
    (m : Motion (restrict H (V.erase v)) p q) (a : Pass F S p q)
    (nz : first p v w L q ≠ 0) :
    ∃ r, Motion (restrict H (V.erase v)) p r ∧ ¬ Pass F S p r ∧ first p v w L r = 0 := by
  obtain ⟨r,mr,bad⟩ := s.marked.deleted s.hv s.out le incl
  let t := first p v w L r / first p v w L q
  exact ⟨_,motion_sub m mr t,fun h => bad (pass_back h a),by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]⟩

lemma first_controls (m : Motion (restrict G (V.erase v)) p q)
    (a : Pass F S p q) (nz : first p v w L q ≠ 0)
    (mr : Motion (restrict G (V.erase v)) p r) (ar : Pass F S p r)
    (zero : first p v w L r = 0) : second p v L r = 0 := by
  obtain ⟨u,mu,bad,z⟩ := s.fail_zero (H := G) le_rfl (fun _ h => restrict_motion h _) m a nz
  by_contra ne
  let t := second p v L u / second p v L r
  have x : first p v w L (u - t • r) = 0 := by rw [map_sub,map_smul,z,zero,smul_zero,sub_zero]
  have y : second p v L (u - t • r) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]
  exact bad (pass_back (s.marked.restore s.out (s.marked.holds _
    (s.extend_both (motion_sub mr mu t) x y))) ar)

lemma test_ratio (m : Motion (restrict G (V.erase v)) p q)
    (a : Pass F S p q) (nz : first p v w L q ≠ 0)
    (mr : Motion (restrict G (V.erase v)) p r) (ar : Pass F S p r) :
    second p v L r = first p v w L r / first p v w L q * second p v L q := by
  let t := first p v w L r / first p v w L q
  have z := s.first_controls m a nz (motion_sub m mr t) (pass_sub ar a t)
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z
  exact z

omit s in
structure Variation (F : Form n) (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) (v w : Fin n)
    (L : Config n 4 →ₗ[ℝ] Mat4) (q : Config n 4) (x : Point 4)
    (R : Rule) (r : Config n 4) : Prop where
  motion : Motion (restrict G (V.erase v)) p r
  aff : Pass F S p r
  diff : ∀ i, i ≠ v → R.vec (p i) 0
  rate : ∀ i, i ≠ v → R.vec (q i) (r i)
  db : R.vec (residual p w L q) (residual p w L r)
  dc : R.vec (polar (L q) (p v)) (polar (L q) x + polar (L r) (p v))
  one : first p v w L r + x ⬝ᵥ residual p w L q = 0
  two : second p v L r + x ⬝ᵥ polar (L q) (p v) = 0

lemma varied (m : Motion (restrict G V) p q) (x : Point 4) :
    ∃ R r, Variation F G V S p v w L q x R r := by
  obtain ⟨M,g⟩ := s.marked.holds _ m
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
    s.marked.diff s.out g dp dr dm,dp,d,db,Rule.mv dQ dv,
    Rule.eqZero (Rule.dot dv db) a,diff_quad da dv b⟩

lemma transversal (m : Motion (restrict G V) p q) (nz : residual p w L q ≠ 0) :
    ∃ R r, Variation F G V S p v w L q (residual p w L q) R r ∧ first p v w L r ≠ 0 := by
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
    (mr : Motion (restrict G (V.erase v)) p r) (ar : Pass F S p r) (k : first p v w L r = 0) :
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

lemma four_active (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) :
    ¬ TrivialOn ((nbr G V v).erase w) p q := by
  let C := (nbr G V v).erase w
  intro tr
  have cv : C ⊆ V.erase v := Subset.trans (erase_subset _ _) nbr_subset
  have bv : C ⊆ V := Subset.trans cv (erase_subset _ _)
  have non := s.neighbour_nontrivial s.hp s.hv s.out m nt
    (Subset.refl (nbr G V v)) nbr_subset (by rw [s.degreeFive]; decide)
  have k : (L q)ᵀ = -(L q) := by
    obtain ⟨K,sk,f⟩ := tr
    rwa [fits_eq s.hp s.four.ge (s.fit q) f]
  have nz : residual p w L q ≠ 0 := by
    intro z
    apply non
    refine ⟨L q,k,fun i hi => ?_⟩
    by_cases e : i = w
    · subst i
      exact sub_eq_zero.mp z
    exact s.fit _ _ (mem_erase.mpr ⟨e,hi⟩)
  let H := G ⊔ SimpleGraph.fromRel (fun i j => i ∈ C ∧ j ∈ C)
  have incl (r) (mr : Motion (restrict G V) p r) : Motion (restrict H (V.erase v)) p r := by
    obtain ⟨M,sk,f⟩ := s.spread s.hp m nt bv tr mr
    refine ⟨mr.1,?_⟩
    intro i j e
    rcases e.2.2 with h|h
    · exact (restrict_motion mr v).2 i j ⟨e.1,e.2.1,h⟩
    have ij : i ∈ C ∧ j ∈ C := ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim id And.symm
    rw [sigma,f i ij.1,f j ij.2]
    exact skew_pair sk _ _
  obtain ⟨R,d,h,dnz⟩ := s.transversal m nz
  have md : Motion (restrict H (V.erase v)) p d := by
    refine ⟨h.motion.1,fun i j e => ?_⟩
    have a := (mem_erase.mp e.1).1
    have b := (mem_erase.mp e.2.1).1
    have z := Rule.eqZero (R.add (Rule.dot (h.diff i a) (h.rate j b))
      (Rule.dot (h.diff j b) (h.rate i a))) ((incl _ m).2 i j e)
    simpa [sigma] using z
  obtain ⟨r,mr,bad,zero⟩ := s.fail_zero (H := H) le_sup_left incl md h.aff dnz
  obtain ⟨M,sk,f⟩ := trivial_of_fixed s.hp s.four.ge mr.1
    (fun i hi j hj ne => mr.2 i j ⟨cv hi,cv hj,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨ne,.inl ⟨hi,hj⟩⟩)⟩)
  have a : Motion (restrict G (V.erase v)) p r :=
    ⟨mr.1,fun i j e => mr.2 i j ⟨e.1,e.2.1,.inl e.2.2⟩⟩
  have z : second p v L r = 0 := by
    change quadratic (L r) (p v) = 0
    rw [fits_eq s.hp s.four.ge (s.fit r) f]
    exact skew_diag sk _
  exact bad (s.marked.restore s.out (s.marked.holds _ (s.extend_both a zero z)))

lemma decompose (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (nz : residual p w L q ≠ 0) :
    ∃ (K : Mat4) (t : Fin n → ℝ), Kᵀ = -K ∧
      (∀ i ∈ nbr G V v, q i = K *ᵥ p i + t i • residual p w L q) ∧
      ((nbr G V v).filter fun i => t i ≠ 0).card ≤ 2 := by
  let b := residual p w L q
  let z := (b ⬝ᵥ b)⁻¹ • b
  have e : z ⬝ᵥ b = 1 := by
    rw [show z = (b ⬝ᵥ b)⁻¹ • b from rfl,smul_dotProduct,smul_eq_mul,
      inv_mul_cancel₀ (show b ⬝ᵥ b ≠ 0 from fun u => nz (Four.dot_self_zero u))]
  obtain ⟨d,f⟩ := Five.factor (L q) b z e (s.on_plane m nz nt)
  let K := L q - vecMulVec b d
  have sk : Kᵀ = -K := by
    apply skew_of_quadratic
    intro y
    simp only [K,quadratic,sub_mulVec,Five.outer_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rw [mul_comm]
    exact sub_eq_zero.mpr (f y)
  let t : Fin n → ℝ := fun i => if i = w then d ⬝ᵥ p i + 1 else d ⬝ᵥ p i
  have fit (i) (hi : i ∈ nbr G V v) : q i = K *ᵥ p i + t i • b := by
    simp only [K,sub_mulVec,Five.outer_apply,t]
    by_cases iw : i = w
    · subst i
      rw [if_pos rfl,add_smul,one_smul]
      change q w = L q *ᵥ p w - _ + (_ + (q w - L q *ᵥ p w))
      abel
    rw [if_neg iw,sub_add_cancel]
    exact s.fit _ i (mem_erase.mpr ⟨iw,hi⟩)
  refine ⟨K,t,sk,fit,?_⟩
  let T := (nbr G V v).filter fun i => t i ≠ 0
  have no : v ∉ T := fun h => notMem_erase _ _ (nbr_subset (mem_filter.mp h).1)
  by_contra! large
  change 2 < T.card at large
  apply nz
  apply orthogonal_four s.hp (show 4 ≤ (insert v T).card by rw [card_insert_of_notMem no]; omega)
  intro i hi
  rcases mem_insert.mp hi with rfl | a
  · exact (s.zero_tests m).1
  obtain ⟨mem,ne⟩ := mem_filter.mp a
  have y := m.1 i
  rw [fit i mem,dotProduct_add,skew_diag sk,zero_add,dotProduct_smul,smul_eq_mul] at y
  exact (mul_eq_zero.mp y).resolve_left ne



end Star
end Rigidity.E3.Bad
