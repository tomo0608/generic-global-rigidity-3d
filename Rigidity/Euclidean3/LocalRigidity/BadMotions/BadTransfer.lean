module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadFan

@[expose] public section

/-! JT Lemma 6.4, first equality, and Lemma 6.6(i). The marked linear
test is equivalent to affinity on the five neighbours. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}
variable {F : Form n} {L : Config n 4 →ₗ[ℝ] Mat4} {ρ : ℝ}
open FiveProof.Star

namespace Star
variable (s : Star F G V S p v w L)
include s

lemma affine (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) :
    AffineOn (nbr G V v) p q := by
  let B := nbr G V v
  let b := residual p w L q
  have bv : B ⊆ V := filter_subset _ _
  by_cases zero : b = 0
  · refine ⟨L q,fun i hi => ?_⟩
    by_cases e : i = w
    · subst i
      exact sub_eq_zero.mp zero
    exact s.fit _ _ (mem_erase.mpr ⟨e,hi⟩)
  obtain ⟨K,t,sk,f,small⟩ := s.decompose m nt zero
  let T := B.filter fun i => t i ≠ 0
  have sz : T.card = 2 := by
    refine le_antisymm small ?_
    by_contra! few
    have big : 4 ≤ (B \ T).card := by
      rw [card_sdiff_of_subset (show T ⊆ B from filter_subset _ _)]
      have h : B.card = 5 := s.degreeFive
      omega
    obtain ⟨D,ds,dc⟩ := exists_subset_card_eq big
    have db : D ⊆ B := Subset.trans ds sdiff_subset
    obtain ⟨a,ha,no⟩ := Finset.not_subset.mp (show ¬ B ⊆ D by
      intro h; have u := card_le_card h; have y : B.card = 5 := s.degreeFive; omega)
    have eq : D = B.erase a := eq_of_subset_of_card_le
      (fun i hi => mem_erase.mpr ⟨fun e => no (e ▸ hi),db hi⟩)
      (by rw [card_erase_of_mem ha,dc]; have h : B.card = 5 := s.degreeFive; omega)
    obtain ⟨M,g⟩ := interpolation s.hp (show (B.erase a).card = 4 by rw [← eq,dc])
    have star : Star F G V S p v a M := ⟨s.toMinimal,s.marked,s.hp,s.hv,s.out,s.degreeFive,ha,g⟩
    apply star.four_active m nt
    change TrivialOn (B.erase a) p q
    rw [← eq]
    refine ⟨K,sk,fun i hi => ?_⟩
    have x : t i = 0 := by_contra fun k =>
      (mem_sdiff.mp (ds hi)).2 (mem_filter.mpr ⟨db hi,k⟩)
    rw [f i (db hi),x,zero_smul,add_zero]
  obtain ⟨a,ha,c,hc,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨ab,ta⟩ := mem_filter.mp ha
  obtain ⟨cb,tc⟩ := mem_filter.mp hc
  have eq : {a,c} = T := eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hc)) (by simp [ne,sz])
  let D := B \ {a,c}
  have dc : D.card = 3 := by
    rw [show D = B \ {a,c} from rfl,eq,card_sdiff_of_subset (show T ⊆ B from filter_subset _ _),sz]
    exact congrArg (fun z : ℕ => z - 2) s.degreeFive
  have db : D ⊆ B := sdiff_subset
  have fixed (i) (hi : i ∈ D) : t i = 0 := by
    by_contra h
    exact (mem_sdiff.mp hi).2 (eq.symm ▸ (show i ∈ T from mem_filter.mpr ⟨db hi,h⟩))
  let k : Config n 4 := fun i => K *ᵥ p i
  have mk : Motion (restrict G V) p k := ⟨fun _ => skew_diag sk _,fun _ _ _ => skew_pair sk _ _⟩
  have diff (i) (hi : i ∈ B) : (q - (1 : ℝ) • k) i = t i • b := by
    rw [one_smul,Pi.sub_apply,f i hi]
    exact add_sub_cancel_left _ _

  let z := q - (1 : ℝ) • k
  have nt' : ¬ TrivialOn S p z := by
    rintro ⟨M,hM,g⟩
    apply nt
    refine ⟨M + K,by rw [transpose_add,hM,sk,neg_add],fun i hi => ?_⟩
    rw [add_mulVec,← g _ hi]
    simp [z,k]
  have nz : residual p w L z ≠ 0 := by
    have e := fits_eq s.hp s.four.ge (s.fit k) (show Fits _ p k K from fun _ _ => rfl)
    have r : residual p w L k = 0 := by
      change k w - L k *ᵥ p w = 0
      rw [e]; exact sub_self _
    simp only [z,map_sub,map_smul,r,smul_zero,sub_zero]
    exact zero
  have act : z a ≠ 0 := by rw [show z a = _ from diff a ab]; exact smul_ne_zero ta zero
  have rat : z c = (t c / t a) • z a := by
    rw [show z c = _ from diff c cb,show z a = _ from diff a ab,smul_smul,div_mul_cancel₀ _ ta]
  have perp : p v ⬝ᵥ z a = 0 := by
    rw [show z a = _ from diff a ab,dotProduct_smul,show p v ⬝ᵥ b = 0 from (s.zero_tests m).1,smul_zero]
  have fan : Fan F G V S p v w L D a c z (t c / t a) :=
    ⟨s,dc,Subset.trans db nbr_subset,nbr_subset ab,nbr_subset cb,motion_sub mk m 1,nt',
      fun i hi => by rw [show z i = _ from diff i (db hi),fixed _ hi,zero_smul],act,rat,perp,nz⟩
  exact False.elim (fan.impossible ab cb ne rfl (div_ne_zero tc ta))

lemma fitted (m : Motion (restrict G V) p q) :
    Fits (nbr G V v) p q (L q) := by
  obtain ⟨r,mr,nt⟩ := s.toCounter.nontrivial s.hp
  obtain ⟨M,g⟩ := s.affine mr nt
  obtain ⟨t,K,_,h⟩ := s.unimotion s.hp mr nt m
  let A := K + t • M
  have f : Fits (nbr G V v) p q A := by
    intro i hi
    have e := h i (mem_filter.mp hi).1
    rw [Pi.sub_apply,Pi.smul_apply,g i hi] at e
    rw [show A = K + t • M from rfl,add_mulVec,smul_mulVec,← e,sub_add_cancel]
  rw [fits_eq s.hp s.four.ge (s.fit q) (show Fits _ p q A from
    fun i hi => f i (mem_erase.mp hi).2)]
  exact f

lemma no_residual (m : Motion (restrict G V) p q) :
    residual p w L q = 0 := sub_eq_zero.mpr (s.fitted m w s.hw)

lemma polar_scale (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (mr : Motion (restrict G (V.erase v)) p r)
    (k : first p v w L r = 0) (j : second p v L r = 0) :
    ∃ t : ℝ, polar (L r) (p v) = t • polar (L q) (p v) := by
  obtain ⟨t,K,sk,f⟩ := s.unimotion s.hp m nt (s.extend_both mr k j)
  have g (i) (hi : i ∈ nbr G V v) : (r - t • q) i = K *ᵥ p i := by
    simpa only [Pi.sub_apply,Function.update_of_ne (mem_erase.mp (nbr_subset hi)).1]
      using f i (mem_filter.mp hi).1
  have eq : L (r - t • q) = K := fits_eq s.hp s.four.ge (s.fit _)
    (fun i hi => g i (mem_erase.mp hi).2)
  rw [map_sub,map_smul] at eq
  have a : L r = K + t • L q := sub_eq_iff_eq_add.mp eq
  refine ⟨t,?_⟩
  simp only [polar,a,transpose_add,transpose_smul,sk,add_mulVec,smul_mulVec,
    neg_mulVec,smul_add]
  abel

lemma polar_ne (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) :
    polar (L q) (p v) ≠ 0 := by
  intro zero
  apply s.four_active m nt
  refine ⟨L q,skew_of_quadratic ?_,s.fit q⟩
  intro x
  obtain ⟨R,r,h⟩ := s.varied m x
  obtain ⟨t,k⟩ := s.polar_scale m nt h.motion
    (by simpa only [s.no_residual m,dotProduct_zero,add_zero] using h.one)
    (by simpa only [zero,dotProduct_zero,add_zero] using h.two)
  have z := Rule.vecEq h.dc (show R.vec 0 0 from fun _ => R.zero) zero
  rw [k,zero,smul_zero,add_zero] at z
  have e := polar_eval (L q) x x
  rw [z,dotProduct_zero] at e
  unfold quadratic
  linarith

lemma transverse (m : Motion (restrict G V) p q)
    (nt : ¬ TrivialOn S p q) :
    ∃ R r, Variation F G V S p v w L q (polar (L q) (p v)) R r ∧
      first p v w L r = 0 ∧ second p v L r ≠ 0 := by
  obtain ⟨R,r,h⟩ := s.varied m (polar (L q) (p v))
  refine ⟨R,r,h,by simpa only [s.no_residual m,dotProduct_zero,add_zero] using h.one,?_⟩
  intro e
  have t := h.two
  rw [e,zero_add] at t
  exact s.polar_ne m nt (Four.dot_self_zero t)

lemma transfer_ker (mr : Motion (restrict G (V.erase v)) p r) :
    Pass F S p r ↔ first p v w L r = 0 := by
  obtain ⟨q,m,nt⟩ := s.toCounter.nontrivial s.hp
  obtain ⟨R,d,h,z,nz⟩ := s.transverse m nt
  constructor
  · intro a
    by_contra bad
    exact nz (s.first_controls mr a bad h.motion h.aff z)
  intro k
  let t := second p v L r / second p v L d
  have b := s.extend_both (motion_sub h.motion mr t)
    (by rw [map_sub,map_smul,k,z,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
  exact pass_back (s.marked.restore s.out (s.marked.holds _ b)) h.aff

lemma transfer_equiv (mr : Motion (restrict G (V.erase v)) p r) :
    Pass F S p r ↔ AffineOn (nbr G V v) p r := by
  rw [s.transfer_ker mr]
  constructor
  · intro k
    obtain ⟨q,m,nt⟩ := s.toCounter.nontrivial s.hp
    obtain ⟨R,d,h,z,nz⟩ := s.transverse m nt
    let t := second p v L r / second p v L d
    have b := s.extend_both (motion_sub h.motion mr t)
      (by rw [map_sub,map_smul,k,z,smul_zero,sub_zero])
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
    have no : v ∉ nbr G V v := fun e => notMem_erase _ _ (nbr_subset e)
    refine affine_back (r := d) (t := t) (affine_restore no ⟨_,s.fitted b⟩) ⟨L d,?_⟩
    intro i hi
    by_cases e : i = w
    · subst i
      exact sub_eq_zero.mp (Rule.vecEq h.db (show R.vec 0 0 from fun _ => R.zero)
        (s.no_residual m))
    exact s.fit d i (mem_erase.mpr ⟨e,hi⟩)
  rintro ⟨A,g⟩
  have e := fits_eq s.hp s.four.ge (s.fit r) (show Fits _ p r A from
    fun i hi => g i (mem_erase.mp hi).2)
  change p v ⬝ᵥ (r w - L r *ᵥ p w) = 0
  rw [e,g w s.hw,sub_self,dotProduct_zero]


end Star
end Rigidity.E3.Bad
