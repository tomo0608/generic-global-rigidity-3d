module

public import Rigidity.Euclidean3.Geometry.Factor

@[expose] public section

/-! Jackson–Tanigawa Lemma 4.2. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
namespace Five
variable {p : Tuple} {U : Space} {C : Tuple →ₗ[ℝ] Point 4} {t : Fin 5 → ℝ}

def Decomposed (p : Tuple) (U : Space) (C : Tuple →ₗ[ℝ] Point 4) (t : Fin 5 → ℝ) :=
  ∀ r ∈ U, ∃ K : Mat4, Kᵀ = -K ∧ ∀ i, r i = K *ᵥ p i + t i • C r

lemma support_small (dec : Decomposed p U C t) (hp : AlgebraicGeneric p)
    (vertex : ∀ r ∈ U, VertexMotion p r)
    (dir : ∀ z, ∃ r ∈ U, C r ≠ 0 ∧ z ⬝ᵥ C r = 0) :
    (univ.filter (fun i => t i ≠ 0)).card ≤ 2 := by
  by_contra! big
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ _ from big)
  obtain ⟨i,_,out⟩ := Finset.not_subset.mp (show ¬ (univ : Finset (Fin 5)) ⊆ D by
    intro h
    have a := card_le_card h
    simp [sz] at a)
  obtain ⟨r,hr,nz,orth⟩ := dir (p i)
  obtain ⟨K,sk,eq⟩ := dec r hr
  apply nz
  apply orthogonal_four hp (show 4 ≤ (insert i D).card by rw [card_insert_of_notMem out,sz])
  intro j hj
  rcases mem_insert.mp hj with rfl | mem
  · exact orth
  have h := vertex r hr j
  rw [eq j,dotProduct_add,skew_diag sk,zero_add,dotProduct_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mem_filter.mp (sub mem)).2

lemma two_active (dec : Decomposed p U C t) (hp : AlgebraicGeneric p)
    (triv : ∀ q, TrivialOn univ p q → q ∈ U)
    {q} (hq : q ∈ U) (nz : C q ≠ 0) {a b : Fin 5} (ne : a ≠ b)
    (ta : t a ≠ 0) (tb : t b ≠ 0)
    (zero : ∀ i ∈ (univ : Finset (Fin 5)) \ {a,b}, t i = 0) : BadB U univ p := by
  let D := (univ : Finset (Fin 5)) \ {a,b}
  have sz : D.card = 3 := by rw [show D = _ from rfl,card_sdiff_of_subset (subset_univ _)]; simp [ne]
  refine ⟨a,mem_univ _,b,mem_univ _,ne,?_,⟨t b / t a,div_ne_zero tb ta,?_⟩,?_⟩
  · intro i hi j hj _ r hr
    obtain ⟨K,sk,eq⟩ := dec r hr
    rw [sigma,eq i,eq j,zero i hi,zero j hj,zero_smul,add_zero,add_zero]
    exact skew_pair sk _ _
  · intro r hr pin
    obtain ⟨K,sk,eq⟩ := dec r hr
    have z : ∀ i ∈ D, K *ᵥ p i = 0 := by
      intro i hi
      have h := eq i
      rw [pin i hi,zero i hi,zero_smul,add_zero] at h
      exact h.symm
    rw [eq b,eq a,skew_pinned sk hp sz z a,skew_pinned sk hp sz z b,zero_add,zero_add,
      smul_smul,div_mul_cancel₀ _ ta]
  obtain ⟨K,sk,eq⟩ := dec q hq
  let z : Tuple := fun i => K *ᵥ p i
  have tr : z ∈ U := triv z ⟨K,sk,fun _ _ => rfl⟩
  have diff (i) : (q - z) i = t i • C q := by
    rw [Pi.sub_apply,eq i]
    exact add_sub_cancel_left _ _
  exact ⟨q-z,U.sub_mem hq tr,fun i hi => by rw [diff,zero i hi,zero_smul],
    by rw [diff]; exact smul_ne_zero ta nz⟩

end Five
open Five in
theorem jt42 : Source.jt42 := by
  intro p hp U triv vertex dim o dep
  obtain ⟨A,fit⟩ := interpolation hp (show ((univ : Finset (Fin 5)).erase o).card = 4 by simp)
  let C := residual p o A
  have prop : Proportional U A C :=
    fun y q hq r hr => dep y q hq r hr _ _ (fit q) (fit r)
  by_cases all : ∀ q ∈ U, C q = 0
  · refine .inl (fun q hq => ⟨A q,fun i _ => ?_⟩)
    by_cases e : i = o
    · subst i
      exact sub_eq_zero.mp (all q hq)
    exact fit q i (mem_erase.mpr ⟨e,mem_univ _⟩)
  push_neg at all
  obtain ⟨q,hq,nz⟩ := all
  obtain ⟨t,dec⟩ := decomposition fit prop dim hq nz
  let T := univ.filter fun i => t i ≠ 0
  have small : T.card ≤ 2 := support_small dec hp vertex (residual_direction fit prop dim hq nz)
  right
  by_cases two : 1 < T.card
  · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
    have eq : {a,b} = T := eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hb)) (by simpa [ne] using small)
    refine .inl (two_active dec hp triv hq nz ne (mem_filter.mp ha).2 (mem_filter.mp hb).2 ?_)
    intro i hi
    by_contra bad
    exact (mem_sdiff.mp hi).2 (eq.symm ▸ (show i ∈ T from mem_filter.mpr ⟨mem_univ _,bad⟩))
  have n : 4 ≤ ((univ : Finset (Fin 5)) \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨X,sub,sz⟩ := exists_subset_card_eq n
  refine .inr ⟨X,sz,?_⟩
  intro r hr
  obtain ⟨K,sk,eq⟩ := dec r hr
  refine ⟨K,sk,fun i hi => ?_⟩
  have z : t i = 0 := by_contra fun bad =>
    (mem_sdiff.mp (sub hi)).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)
  rw [eq i,z,zero_smul,add_zero]

end Rigidity.E3
