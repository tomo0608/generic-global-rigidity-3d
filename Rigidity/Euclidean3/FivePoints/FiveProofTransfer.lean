module

public import Rigidity.Euclidean3.FivePoints.FiveProofVariation

@[expose] public section

/-! Transfer the affine five-point condition to the neighbourhood
of every external vertex of degree five. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V B : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {L : Config n 4 →ₗ[ℝ] Mat4}

namespace Star
variable (s : Star G V S p v w L)
include s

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
  obtain ⟨r,mr,bad,zero⟩ := s.nonaffine_zero incl md h.aff dnz
  obtain ⟨M,sk,f⟩ := trivial_of_fixed s.hp s.four.ge mr.1
    (fun i hi j hj ne => mr.2 i j ⟨cv hi,cv hj,.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨ne,.inl ⟨hi,hj⟩⟩)⟩)
  have a : Motion (restrict G (V.erase v)) p r :=
    ⟨mr.1,fun i j e => mr.2 i j ⟨e.1,e.2.1,.inl e.2.2⟩⟩
  have z : second p v L r = 0 := by
    change quadratic (L r) (p v) = 0
    rw [fits_eq s.hp s.four.ge (s.fit r) f]
    exact skew_diag sk _
  exact bad (affine_restore s.out (s.aff.1 _ (s.extend_both a zero z)))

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


lemma affine (jt : Source.jt44) (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) :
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
    have star : Star G V S p v a M := ⟨s.toMinimal,s.hp,s.hv,s.out,s.degreeFive,ha,g⟩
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
  have all (r) (mr : Motion (restrict G V) p r) :
      ∃ (M : Mat4) (u : ℝ), Mᵀ = -M ∧ ∀ i ∈ B, r i = M *ᵥ p i + t i • (u • b) := by
    obtain ⟨u,R,hR,g⟩ := s.unimotion s.hp m nt mr
    refine ⟨R + u • K,u,by rw [transpose_add,transpose_smul,hR,sk,smul_neg,neg_add],?_⟩
    intro i hi
    have z := g i (bv hi)
    rw [Pi.sub_apply,Pi.smul_apply,f i hi,smul_add,smul_comm u (t i)] at z
    rw [add_mulVec,smul_mulVec,add_assoc]
    exact sub_eq_iff_eq_add.mp z
  exfalso
  apply (jt (restrict G V) p s.hp B s.degreeFive).2
  refine ⟨a,ab,c,cb,ne,?_,⟨t c / t a,div_ne_zero tc ta,?_⟩,?_⟩
  · intro i hi j hj _ r mr
    obtain ⟨M,u,hM,g⟩ := all r mr
    rw [sigma,g i (db hi),g j (db hj),fixed _ hi,fixed _ hj,zero_smul,add_zero,add_zero]
    exact skew_pair hM _ _
  · intro r mr pin
    obtain ⟨M,u,hM,g⟩ := all r mr
    have z (i) (hi : i ∈ D) : M *ᵥ p i = 0 := by
      have h := g i (db hi)
      rw [pin i hi,fixed _ hi,zero_smul,add_zero] at h
      exact h.symm
    rw [g c cb,g a ab,skew_pinned hM s.hp dc z c,skew_pinned hM s.hp dc z a,
      zero_add,zero_add,smul_smul (t c / t a),div_mul_cancel₀ _ ta]
  let k : Config n 4 := fun i => K *ᵥ p i
  have mk : Motion (restrict G V) p k := ⟨fun _ => skew_diag sk _,fun _ _ _ => skew_pair sk _ _⟩
  have diff (i) (hi : i ∈ B) : (q - (1 : ℝ) • k) i = t i • b := by
    rw [one_smul,Pi.sub_apply,f i hi]
    exact add_sub_cancel_left _ _
  exact ⟨_,motion_sub mk m 1,fun i hi => by rw [diff i (db hi),fixed _ hi,zero_smul],
    by rw [diff a ab]; exact smul_ne_zero ta zero⟩

end Star

theorem Minimal.transfer (jt : Source.jt44) (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hv : v ∈ V) (five : Five G V S v) :
    AffineNontrivial {q | Motion (restrict G V) p q} (nbr G V v) p := by
  obtain ⟨out,sz⟩ := five
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nbr G V v).card by omega)
  obtain ⟨L,f⟩ := interpolation hp (show ((nbr G V v).erase w).card = 4 by
    rw [card_erase_of_mem hw,sz])
  have s : Star G V S p v w L := ⟨c,hp,hv,out,sz,hw,f⟩
  obtain ⟨q,m,nt⟩ := c.aff.2
  obtain ⟨A,g⟩ := s.affine jt m nt
  refine ⟨?_,q,m,c.neighbour_nontrivial hp hv out m nt (Subset.refl _) nbr_subset (by omega)⟩
  intro r mr
  obtain ⟨t,K,_,h⟩ := c.unimotion hp m nt mr
  refine ⟨K + t • A,fun i hi => ?_⟩
  have e := h i (mem_filter.mp hi).1
  rw [Pi.sub_apply,Pi.smul_apply,g i hi] at e
  rw [add_mulVec,smul_mulVec,← e,sub_add_cancel]

theorem Minimal.open_neighbourhood (jt : Source.jt44) (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hv : v ∈ V) (five : Five G V S v)
    (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v) : ¬ G.Adj i j := by
  intro adj
  exact (jt (restrict G V) p hp _ five.2).1
    ⟨c.transfer jt hp hv five,i,hi,j,hj,adj.ne,
      fun _ m => m.2 _ _ ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1,adj⟩⟩

end Rigidity.E3.FiveProof
