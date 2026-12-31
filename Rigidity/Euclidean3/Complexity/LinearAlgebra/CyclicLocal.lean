module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicFactor

@[expose] public section

/-! A circuit vertex of degree four or five has a complete neighbourhood
in the closure. Two active residual coefficients give the pinned ratio
excluded by JT Theorem 4.4. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cyclic
open FiveProof FiveProof.Star
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 4}
  {v w a b i j : Fin n} {L : Config n 4 →ₗ[ℝ] Mat4}
  {t : Fin n → ℝ} {C : Config n 4 →ₗ[ℝ] Point 4}

lemma Moving.two (s : Moving G V v p) (jt : Source.jt44)
    (ha : a ∈ nbr G V v) (hb : b ∈ nbr G V v) (ne : a ≠ b)
    (ta : t a ≠ 0) (tb : t b ≠ 0)
    (zero : ∀ i ∈ nbr G V v \ {a,b}, t i = 0)
    (dec : ∀ r, Motion (restrict G (V.erase v)) p r → ∃ K : Mat4, Kᵀ = -K ∧
        ∀ i ∈ nbr G V v, r i = K *ᵥ p i + t i • C r) : False := by
  let D := nbr G V v \ {a,b}
  have sz : D.card = 3 := by
    have sub : ({a,b} : Finset (Fin n)) ⊆ nbr G V v :=
      insert_subset ha (singleton_subset_iff.mpr hb)
    rw [show D = _ from rfl,card_sdiff_of_subset sub,s.five]
    simp [ne]
  obtain ⟨q,m,nt,_⟩ := s.nontrivial
  obtain ⟨K,sk,f⟩ := dec q m
  have nz : C q ≠ 0 := by
    intro z
    exact nt ⟨K,sk,fun i hi => by rw [f i hi,z,smul_zero,add_zero]⟩
  apply (jt (restrict G (V.erase v)) p s.hp _ s.five).2
  refine ⟨a,ha,b,hb,ne,?_,⟨t b / t a,div_ne_zero tb ta,?_⟩,?_⟩
  · intro i hi j hj _ r mr
    obtain ⟨M,k,g⟩ := dec r mr
    rw [sigma,g i (mem_sdiff.mp hi).1,g j (mem_sdiff.mp hj).1,
      zero i hi,zero j hj,zero_smul,add_zero,add_zero]
    exact skew_pair k _ _
  · intro r mr pin
    obtain ⟨M,k,g⟩ := dec r mr
    have z : ∀ i ∈ D, M *ᵥ p i = 0 := by
      intro i hi
      have h := g i (mem_sdiff.mp hi).1
      rw [pin i hi,zero i hi,zero_smul,add_zero] at h
      exact h.symm
    rw [g b hb,g a ha,skew_pinned k s.hp sz z a,skew_pinned k s.hp sz z b,zero_add,zero_add,
      smul_smul,div_mul_cancel₀ _ ta]
  let u : Config n 4 := fun i => K *ᵥ p i
  have mu : Motion (restrict G (V.erase v)) p u :=
    ⟨fun _ => skew_diag sk _,fun _ _ _ => skew_pair sk _ _⟩
  have diff (i) (hi : i ∈ nbr G V v) : (q - (1 : ℝ) • u) i = t i • C q := by
    rw [one_smul,Pi.sub_apply,f i hi]
    exact add_sub_cancel_left _ _
  exact ⟨_,motion_sub mu m 1,fun i hi => by rw [diff _ (mem_sdiff.mp hi).1,zero i hi,zero_smul],
    by rw [diff a ha]; exact smul_ne_zero ta nz⟩

theorem Moving.impossible (s : Moving G V v p) (jt : Source.jt44) : False := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nbr G V v).card by rw [s.five]; decide)
  obtain ⟨L,fit⟩ := interpolation s.hp (s.four hw)
  obtain ⟨t,small,dec⟩ := s.decomposition hw fit jt
  let T := (nbr G V v).filter fun i => t i ≠ 0
  by_cases two : 1 < T.card
  · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
    have eq : {a,b} = T := eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr hb)) (by simpa [ne] using small)
    refine s.two jt (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 ?_ dec
    intro i hi
    by_contra bad
    exact (mem_sdiff.mp hi).2 (eq.symm ▸ (show i ∈ T from mem_filter.mpr ⟨(mem_sdiff.mp hi).1,bad⟩))
  obtain ⟨a,ha,sub⟩ : ∃ a ∈ nbr G V v, T ⊆ {a} := by
    rcases eq_empty_or_nonempty T with e|⟨a,ha⟩
    · exact ⟨w,hw,by simp [e]⟩
    refine ⟨a,(mem_filter.mp ha).1,fun i hi => mem_singleton.mpr ?_⟩
    exact card_le_one.mp (not_lt.mp two) i hi a ha
  apply s.active ha
  intro r mr
  obtain ⟨K,sk,f⟩ := dec r mr
  refine ⟨K,sk,fun i hi => ?_⟩
  have z : t i = 0 := by_contra fun bad =>
    (mem_erase.mp hi).1 (mem_singleton.mp (sub (mem_filter.mpr ⟨(mem_erase.mp hi).2,bad⟩)))
  rw [f _ (mem_erase.mp hi).2,z,zero_smul,add_zero]

theorem closed_neighbours (jt : Source.jt44) (red : Redundant G V)
    (hv : v ∈ V) (big : 4 ≤ (nbr G V v).card) (small : (nbr G V v).card ≤ 5)
    (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v) (ne : i ≠ j) : Closed G V i j := by
  obtain ⟨p,hp⟩ := (Four.dense_algebraic n 4).nonempty
  change AlgebraicGeneric p at hp
  by_cases five : (nbr G V v).card = 5
  · exact by_contra fun bad => (moving_of_pair red hp hv five hi hj ne bad).impossible jt
  obtain ⟨a,ha⟩ := generic_exists n
  apply closed_restrict ha _ (mem_filter.mp hj).1
  apply (fixed_iff_closed hp ne).mp
  intro q m
  obtain ⟨K,sk,f⟩ := degree_four red hv hp (by omega) (restrict_motion m _)
  rw [sigma,f i hi,f j hj]
  exact skew_pair sk _ _

end Rigidity.E3.Cyclic
