module

public import Rigidity.Euclidean3.Covers.CrossRank

@[expose] public section

/-! On a modular pair of edge sets, rates with the same boundary data
can be pasted. For a sharp clique cover this gives a direct test for
membership in the common stress kernel. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V X Y : Finset (Fin n)} {F D : Pairs n}
  {p : Config n 3} {x : Fin n → ℝ}

lemma modular_flex (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V) (ds : D ⊆ pairs V)
    (eq : euclideanRank V F + euclideanRank V D ≤
      euclideanRank V (F ∪ D) + euclideanRank V (F ∩ D)) :
    flex V p F ⊔ flex V p D = flex V p (F ∩ D) := by
  have un : flex V p (F ∪ D) = flex V p F ⊓ flex V p D := by
    apply le_antisymm (le_inf (flex_anti subset_union_left (union_subset fs ds))
      (flex_anti subset_union_right (union_subset fs ds)))
    intro u hu
    apply (mem_flex (union_subset fs ds)).mpr
    intro e he
    exact (mem_union.mp he).elim ((mem_flex fs).mp hu.1 e) ((mem_flex ds).mp hu.2 e)
  have le : flex V p F ⊔ flex V p D ≤ flex V p (F ∩ D) :=
    sup_le (flex_anti inter_subset_left fs) (flex_anti inter_subset_right ds)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (flex V p F) (flex V p D)
  rw [← un] at dim
  have a := Submodule.finrank_mono le
  have b := rank_null hp V F
  have c := rank_null hp V D
  have d := rank_null hp V (F ∪ D)
  have e := rank_null hp V (F ∩ D)
  exact Submodule.eq_of_le_of_finrank_eq le (by omega)

def Attained (F : Pairs n) (p : Config n 3) (x : Fin n → ℝ) : Prop :=
  ∀ t : Fin n → ℝ, ∃ u, ∀ e ∈ F, vel p u e.1 e.2 = (t e.1 - t e.2) * (x e.1 - x e.2)

lemma AffineValues.attained (a : AffineValues X p x) : Attained (pairs X) p x := by
  obtain ⟨c,z,h⟩ := a
  intro t
  refine ⟨fun i => t i • z,fun e m => ?_⟩
  obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp m).1
  rw [h _ i,h _ j,vel,← sub_smul,dotProduct_smul,smul_eq_mul,sub_dotProduct]
  ring

lemma Attained.paste (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V) (ds : D ⊆ pairs V)
    (eq : euclideanRank V F + euclideanRank V D ≤
      euclideanRank V (F ∪ D) + euclideanRank V (F ∩ D))
    (a : Attained F p x) (b : Attained D p x) : Attained (F ∪ D) p x := by
  intro t
  obtain ⟨u,hu⟩ := a t
  obtain ⟨w,hw⟩ := b t
  have lin (u w : Config n 3) (i j) : vel p (u - w) i j = vel p u i j - vel p w i j := by
    simp only [vel,Pi.sub_apply,dotProduct_sub]
    ring
  have k : u - w ∈ flex V p (F ∩ D) := by
    apply (mem_flex (Subset.trans inter_subset_left fs)).mpr
    intro e he
    obtain ⟨l,r⟩ := mem_inter.mp he
    rw [lin,hu _ l,hw _ r,sub_self]
  rw [← modular_flex hp fs ds eq] at k
  obtain ⟨v,hv,z,hz,h⟩ := Submodule.mem_sup.mp k
  refine ⟨u-v,fun e he => ?_⟩
  rcases mem_union.mp he with l|r
  · rw [lin,(mem_flex fs).mp hv _ l,sub_zero,hu _ l]
  have q : u - v = w - -z := by rw [sub_eq_iff_eq_add'.mp (show u - w = v + z from h.symm)]; abel
  rw [q,lin,(mem_flex ds).mp ((flex V p D).neg_mem hz) _ r,sub_zero,hw _ r]


theorem Attained.shared (a : Attained F p x) (sub : edges G V ⊆ F) :
    SharedKernel G V p x := by
  intro M s
  funext k
  let t : Fin n → ℝ := Pi.single k 1
  obtain ⟨u,h⟩ := a t
  let f := fun i j => t i * (M i j * (x i - x j))
  have z (i j) : M i j * vel p u i j = f i j + f j i := by
    unfold f
    rw [s.symm.apply i j]
    by_cases m : M i j = 0
    · simp [m]
    obtain ⟨hi,hj,rfl|adj⟩ := s.support i j m
    · simp [vel]
    have e := h _ (sub (pair_edge hi hj adj))
    rcases lt_or_gt_of_ne adj.ne with l|l
    · simp only [pairOf,min_eq_left l.le,max_eq_right l.le] at e
      rw [e]; ring
    simp only [pairOf,min_eq_right l.le,max_eq_left l.le] at e
    rw [vel_comm,e]; ring
  have eq := s.virtual_work u
  simp_rw [z,sum_add_distrib] at eq
  rw [sum_comm (f := fun i j => f j i)] at eq
  have val : ∑ i, ∑ j, f i j = -(M *ᵥ x) k := by
    have r : ∑ j, M k j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant k
    rw [sum_eq_single k]
    · simp only [f,t,Pi.single_eq_same,one_mul,mul_sub,sum_sub_distrib,← sum_mul,r,
        zero_mul,zero_sub]
      rfl
    · intro b _ ne
      simp [f,t,Pi.single_apply,ne]
    simp
  rw [val] at eq
  change (M *ᵥ x) k = 0
  linarith

theorem shell_attained (hp : AlgebraicGeneric p) (size : 5 ≤ V.card) {L : Blocks n}
    (sh : Shell X 3 L) (xs : X ⊆ V) (eq : (euclideanRank V (covered L) : ℤ) = value X L)
    (aff : ∀ Y ∈ L, AffineValues Y p x) : Attained (covered L) p x := by
  have m := euclidean_matroid V
  induction L using List.reverseRecOn generalizing X with
  | nil => exact fun _ => ⟨0,by simp [covered]⟩
  | append_singleton A Y ih =>
    obtain ⟨sa,va⟩ := shell_prefix sh
    obtain ⟨asy,an⟩ := m.shell_bound size sa (Subset.trans va xs)
    obtain ⟨ys,yn⟩ := sh.size Y (by simp)
    have yv := Subset.trans ys xs
    have sm := m.submod _ asy _ (pairs_mono yv)
    have sub : covered A ∩ pairs Y ⊆ pairs (Y ∩ vertices A) := by
      rw [inter_comm Y,← pairs_inter]
      exact inter_subset_inter covered_subset (Subset.refl _)
    have small := m.small size (Subset.trans inter_subset_left yv) (sh.order A Y [] rfl) sub
    have le := m.clique_upper size yv (by omega)
    have val := value_snoc sh
    rw [covered_snoc] at eq ⊢
    apply Attained.paste hp asy (pairs_mono yv) (by omega)
    · exact ih sa (Subset.trans va xs) (by omega) (fun _ k => aff _ (by simp [k]))
    exact (aff _ (by simp)).attained

end Rigidity.E3
