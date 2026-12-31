module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorTangent
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorPattern

@[expose] public section

/-! The dimension of the space of rates visible on a subset of labels. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


lemma flip_zero : rate p u i j = 0 ↔ rate p u j i = 0 := by rw [rate_flip,neg_eq_zero]

@[simp] lemma rate_self (p : Config n 2) (u : Config n 3) (i : Fin n) :
    rate p u i i = 0 := by simp [rate]

lemma mem_clique : u ∈ flex p (pairs S) ↔ ∀ i ∈ S, ∀ j ∈ S, rate p u i j = 0 := by
  rw [mem_flex (Subset.refl _)]
  constructor
  · intro h i hi j hj
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact h (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt⟩)
    · exact rate_self _ _ _
    exact flip_zero.mpr (h (j,i) (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,gt⟩))
  intro h e he
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp he).1
  exact h _ a _ b

lemma frozen_mark : flex p (pairs S) ≤ mark p S :=
  fun u hu i hi => ⟨u i,(mem_clique.mp hu) i hi⟩

lemma flex_union (fs : F ⊆ pairs V) (ds : D ⊆ pairs V) (p : Config n 2) :
    flex p (F ∪ D) = flex p F ⊓ flex p D := by
  apply le_antisymm (le_inf (flex_anti subset_union_left (union_subset fs ds))
    (flex_anti subset_union_right (union_subset fs ds)))
  intro u hu
  apply (mem_flex (union_subset fs ds)).mpr
  intro e he
  exact (mem_union.mp he).elim ((mem_flex fs).mp hu.1 e) ((mem_flex ds).mp hu.2 e)

def cost (p : Config n 2) (M : Submodule ℝ (Config n 3)) (D : Pairs n) : ℕ :=
  finrank ℝ (M.map (rows D p))

abbrev width (p : Config n 2) (S : Finset (Fin n)) (M : Submodule ℝ (Config n 3)) :=
  cost p M (pairs S)

lemma cost_dim (p : Config n 2) (M : Submodule ℝ (Config n 3)) (D : Pairs n) :
    cost p M D + finrank ℝ (M ⊓ flex p D : Submodule ℝ (Config n 3)) = finrank ℝ M :=
  map_null _ _

lemma cost_mono (h : M ≤ W) : cost p M D ≤ cost p W D :=
  Submodule.finrank_mono (Submodule.map_mono h)

lemma cost_card (p : Config n 2) (M : Submodule ℝ (Config n 3)) (D : Pairs n) :
    cost p M D ≤ D.card := by
  unfold cost
  simpa using Submodule.finrank_le (M.map (rows D p))

lemma cost_rank (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V) (ds : D ⊆ pairs V) :
    cost p (flex p F) D + cofactorRank F = cofactorRank (F ∪ D) := by
  have a := rank_null hp (F ∪ D)
  rw [flex_union fs ds] at a
  have b := rank_null hp F
  have c := cost_dim p (flex p F) D
  omega

lemma cost_zero : cost p M D = 0 ↔ M ≤ flex p D := by
  have a := cost_dim p M D
  constructor
  · intro h
    rw [← inf_eq_left]
    exact Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  intro h
  rw [inf_eq_left.mpr h] at a
  omega

lemma cost_le (z : M ⊓ flex p D ≤ flex p F) : cost p M F ≤ cost p M D := by
  have a := cost_dim p M D
  have b := cost_dim p M F
  have h := Submodule.finrank_mono (le_inf (inf_le_left (b := flex p D)) z)
  omega

def rv (p : Config n 2) (M : Submodule ℝ (Config n 3)) (i j : Fin n) (z : M) :=
  rate p z.val i j

abbrev bar (i j : Fin n) := pairs {i,j}

lemma bar_sub (hi : i ∈ S) (hj : j ∈ S) : bar i j ⊆ pairs S :=
  pairs_mono (insert_subset hi (singleton_subset_iff.mpr hj))

lemma bar_card (i j : Fin n) : (bar i j).card ≤ 1 := by
  have h := pairs_twice ({i,j} : Finset _)
  by_cases ne : i = j
  · subst j; unfold bar; rw [insert_eq_of_mem (mem_singleton_self _)] at h ⊢; rw [card_singleton] at h; omega
  simp [ne] at h
  unfold bar
  omega

lemma mem_bar : u ∈ flex p (bar i j) ↔ rate p u i j = 0 := by
  rw [mem_clique]
  simp [flip_zero (p := p) (u := u) (i := j) (j := i)]

lemma add_cost (fs : F ⊆ pairs V) (ds : D ⊆ pairs V) (p : Config n 2)
    (M : Submodule ℝ (Config n 3)) :
    cost p M (F ∪ D) = cost p M F + cost p (M ⊓ flex p F) D := by
  have a := cost_dim p M (F ∪ D)
  rw [flex_union fs ds,← inf_assoc] at a
  have b := cost_dim p M F
  have c := cost_dim p (M ⊓ flex p F) D
  omega

lemma bar_cost (h : Pattern.Live (rv p M) i j) : cost p M (bar i j) = 1 := by
  have ub := (cost_card p M (bar i j)).trans (bar_card i j)
  have nz : cost p M (bar i j) ≠ 0 := by
    obtain ⟨z,hz⟩ := h
    exact fun e => hz (mem_bar.mp (cost_zero.mp e z.property))
  omega

lemma rv_sym (i j : Fin n) (z : M) : rv p M i j z = 0 ↔ rv p M j i z = 0 := flip_zero

lemma live_pick (h : 1 ≤ width p S M) :
    ∃ i ∈ S, ∃ j ∈ S, Pattern.Live (rv p M) i j := by
  by_contra! bad
  have z : cost p M (pairs S) = 0 := cost_zero.mpr fun u hu =>
    mem_clique.mpr fun i hi j hj => by_contra fun nz => bad i hi j hj ⟨⟨u,hu⟩,nz⟩
  unfold width at h
  omega

lemma bar_sum (p : Config n 2) (M : Submodule ℝ (Config n 3)) (i j k l : Fin n) :
    cost p M (bar i j ∪ bar k l) = cost p M (bar i j) +
      cost p (M ⊓ flex p (bar i j)) (bar k l) :=
  add_cost (pairs_mono (subset_univ _)) (pairs_mono (subset_univ _)) _ _

lemma two_cost (h : Pattern.Live (rv p M) i j) :
    cost p M (bar i j ∪ bar k l) = 2 ↔ ∃ z, rv p M i j z = 0 ∧ rv p M k l z ≠ 0 := by
  rw [bar_sum,bar_cost h]
  constructor
  · intro e
    by_contra! bad
    have he : cost p (M ⊓ flex p (bar i j)) (bar k l) = 0 :=
      cost_zero.mpr fun u hu => mem_bar.mpr (bad ⟨u,hu.1⟩ (mem_bar.mp hu.2))
    omega
  rintro ⟨z,eq,nz⟩
  have e : Pattern.Live (rv p (M ⊓ flex p (bar i j))) k l :=
    ⟨⟨_,z.property,mem_bar.mpr eq⟩,nz⟩
  rw [bar_cost e]

lemma apart_cost : cost p M (bar i j ∪ bar k l) = 2 ↔ Apart (rv p M) i j k l := by
  constructor
  · intro e
    have t (a b c d : Fin n) (q : cost p M (bar a b ∪ bar c d) = 2) :
        ∃ z, rv p M a b z = 0 ∧ rv p M c d z ≠ 0 := by
      apply (two_cost _).mp q
      by_contra h
      have z : cost p M (bar a b) = 0 := cost_zero.mpr fun u hu =>
        mem_bar.mpr (by_contra fun nz => h ⟨⟨u,hu⟩,nz⟩)
      rw [bar_sum,z] at q
      have := (cost_card p (M ⊓ flex p (bar a b)) (bar c d)).trans (bar_card c d)
      omega
    refine ⟨t _ _ _ _ e,?_⟩
    rw [union_comm] at e
    obtain ⟨z,a,b⟩ := t _ _ _ _ e
    exact ⟨z,b,a⟩
  rintro ⟨h,z,nz,_⟩
  exact (two_cost ⟨z,nz⟩).mpr h

lemma rv_mon (i j k l : Fin n) (a : Pattern.Live (rv p M) i j)
    (b : Pattern.Live (rv p M) k l) (d : ¬ Apart (rv p M) i j k l) (z : M) :
    rv p M i j z = 0 ↔ rv p M k l z = 0 := by
  rw [← apart_cost] at d
  constructor
  · exact fun e => by_contra fun nz => d ((two_cost a).mpr ⟨z,e,nz⟩)
  rw [union_comm] at d
  exact fun e => by_contra fun nz => d ((two_cost b).mpr ⟨z,e,nz⟩)

lemma extend_live (h : 2 ≤ width p S M) (a : Pattern.Live (rv p M) i j) :
    ∃ k ∈ S, ∃ l ∈ S, Apart (rv p M) i j k l := by
  by_contra! bad
  have le : width p S M ≤ cost p M (bar i j) := by
    apply cost_le
    intro u hu
    apply mem_clique.mpr
    intro k hk l hl
    exact by_contra fun nz => bad k hk l hl (apart_cost.mp ((two_cost a).mpr
      ⟨⟨u,hu.1⟩,mem_bar.mp hu.2,nz⟩))
  rw [bar_cost a] at le
  omega

end Rigidity.E3.Cofactor
