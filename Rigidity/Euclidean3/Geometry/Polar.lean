module

public import Rigidity.Euclidean3.Geometry.Nine

@[expose] public section

/-! A nontrivial motion of a closed K₄,₅ changes every within-part
pair. In particular no appeal to the type-A exclusion is required here. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V S A : Finset (Fin n)} {p q : Config n 4} {i j : Fin n}

lemma polar_flip (x y : Point 4) (M : Mat4) : x ⬝ᵥ -(Mᵀ *ᵥ y) = -(y ⬝ᵥ M *ᵥ x) := by
  rw [dotProduct_neg,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec]

lemma CommonFour.trivial (d : CommonFour G univ S A) (hp : AlgebraicGeneric p)
    (sz : S.card = 5) (m : Motion G p q) (ne : i ≠ j)
    (side : (i ∈ S ∧ j ∈ S) ∨ (i ∈ A ∧ j ∈ A))
    (z : sigma p q i j = 0) : TrivialOn S p q := by
  obtain ⟨M,fit⟩ := common_affine hp d m
  have op (k) (hk : k ∈ A) : q k = -(Mᵀ *ᵥ p k) := by
    apply opposite hp (by omega : 4 ≤ S.card) fit
    intro l hl
    have e := d.2.2 k hk l hl
    exact (fixed_iff_closed hp e.1).mpr e _ m
  have dis : Disjoint A S := disjoint_left.mpr fun _ h => (mem_sdiff.mp (d.1 h)).2
  have size : (A ∪ S).card = 9 := by rw [card_union_of_disjoint dis,sz,d.2.1]
  have hj : i ∈ A ∪ S ∧ j ∈ A ∪ S := by simp only [mem_union]; tauto
  refine ⟨M,nine_skew hp size hj.1 hj.2 ne ?_ ?_,fit⟩
  · intro k hk
    have a := m.1 k
    rcases mem_union.mp hk with h|h
    · rw [op _ h,polar_flip,neg_eq_zero] at a
      exact a
    rw [fit _ h] at a
    exact a
  rcases side with ⟨x,y⟩|⟨x,y⟩
  · rwa [sigma,fit i x,fit j y] at z
  rw [sigma,op i x,op j y,polar_flip,polar_flip] at z
  linarith

lemma CommonFour.no_side (d : CommonFour G V S A) (sub : S ⊆ V) (sz : S.card = 5)
    (miss : (missing G V S).Nonempty) (ne : i ≠ j)
    (side : (i ∈ S ∧ j ∈ S) ∨ (i ∈ A ∧ j ∈ A)) : ¬ Closed G V i j := by
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨a,hy,_⟩ := generic_scale hp
  rw [← missing_lift sub] at miss
  obtain ⟨_,q,m,bad⟩ := common_nontrivial hy d.lift miss
  intro c
  exact bad (d.lift.trivial hy sz m ne side ((fixed_iff_closed hy ne).mpr (closed_lift hp c) q m))

lemma CommonFour.all_missing (d : CommonFour G univ S A) (sz : S.card = 5)
    (miss : (missing G univ S).Nonempty) : missing G univ S = pairs S := by
  apply filter_true_of_mem
  intro e he
  obtain ⟨m,lt⟩ := mem_filter.mp he
  exact d.no_side (subset_univ _) sz miss lt.ne (.inl (mem_product.mp m))

lemma CommonFour.one_dim (d : CommonFour G univ S A) (hp : AlgebraicGeneric p)
    (sz : S.card = 5) (a : AffineNontrivial {q | Motion G p q} S p) :
    OneDimOn {q | Motion G p q} S p := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨_,q,m,bad⟩ := a
  have nz : sigma p q i j ≠ 0 := fun eq => bad (d.trivial hp sz m ne (.inl ⟨hi,hj⟩) eq)
  refine ⟨q,m,bad,fun r mr => ⟨sigma p r i j / sigma p q i j,?_⟩⟩
  apply d.trivial hp sz (motion_sub m mr _) ne (.inl ⟨hi,hj⟩)
  rw [show ∀ t : ℝ, sigma p (r - t • q) i j = sigma p r i j - t * sigma p q i j by
    intro t
    simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    ring,div_mul_cancel₀ _ nz,sub_self]


lemma nontrivial_missing (hp : AlgebraicGeneric p) (sz : S.card = 5)
    (a : AffineNontrivial {q | Motion G p q} S p) : (missing G univ S).Nonempty := by
  obtain ⟨aff,q,m,bad⟩ := a
  by_contra empty
  apply bad
  apply fixed_trivial hp (by omega : 4 ≤ S.card) (aff q m)
  have z (x) (hx : x ∈ S) (y) (hy : y ∈ S) (lt : x < y) : sigma p q x y = 0 := by
    have c : Closed G univ x y := by
      by_contra k
      exact empty ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,lt⟩,k⟩⟩
    exact (fixed_iff_closed hp lt.ne).mpr c q m
  intro i hi j hj
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact z _ hi _ hj lt
  · have k : Motion G p q := m
    simp [sigma,k.1 i]
  simpa [sigma,add_comm] using z _ hj _ hi lt

theorem affineFive_iff : Statement.affineFive ↔ FiveForward := by
  refine ⟨fun h _ G p hp S sz a => ((h G p hp S sz).1.mp a).1,?_⟩
  intro forward n G p hp S sz
  refine ⟨⟨fun a => ⟨forward G p hp S sz a,nontrivial_missing hp sz a⟩,?_⟩,?_⟩
  · rintro ⟨⟨_,d⟩,m⟩
    exact common_nontrivial hp d m
  intro a
  obtain ⟨_,d⟩ := forward G p hp S sz a
  exact ⟨d.one_dim hp sz a,d.all_missing sz (nontrivial_missing hp sz a)⟩

theorem no_type_a (forward : FiveForward) (hp : AlgebraicGeneric p) (sz : S.card = 5) :
    ¬ BadA {q | Motion G p q} S p := by
  rintro ⟨a,i,hi,j,hj,ne,f⟩
  obtain ⟨_,d⟩ := forward G p hp S sz a
  obtain ⟨_,q,m,bad⟩ := a
  exact bad (d.trivial hp sz m ne (.inl ⟨hi,hj⟩) (f q m))

theorem dichotomy_of_forward (cgt : Source.cgt210) (five : FiveForward) : Statement.dichotomy := by
  apply dichotomy_of_branches (distance_of_five (affineFive_iff.mpr five))
  intro n G V v s b
  refine ⟨?_,b.not_global cgt s⟩
  obtain ⟨sz,_,d⟩ := b
  have h := missing_lift (show nbr G V v ⊆ V.erase v from nbr_subset) G
  rw [← h]
  exact d.lift.all_missing sz (h.symm ▸ missing_star s)

end Rigidity.E3
