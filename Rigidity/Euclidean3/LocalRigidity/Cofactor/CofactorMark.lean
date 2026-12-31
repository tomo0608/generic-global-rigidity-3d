module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorHubs

@[expose] public section

/-! With a fixed centre, correctable rates are determined by any
two adjacent edges of the remaining four vertices. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


lemma missing_edge (hp : AlgebraicGeneric p) (sz : S.card = 5) {e : Fin n × Fin n}
    (he : e ∈ pairs S)
    (z : ∀ f ∈ pairs S, f ≠ e → rate p u f.1 f.2 = 0) :
    rate p u e.1 e.2 = 0 := by
  by_contra nz
  have c := rank_strict hp (erase_subset e (pairs S)) (Subset.refl _)
    ((mem_flex (erase_subset _ _)).mpr fun _ h => z _ (mem_erase.mp h).2 (mem_erase.mp h).1)
    (fun h => nz ((mem_flex (Subset.refl _)).mp h _ he))
  rw [k5_independent (Subset.refl _) sz (erase_ssubset he),card_erase_of_mem he] at c
  have h := ((cofactor_matroid S).circuit S (Subset.refl _) sz).1
  omega

lemma third_label (sz : S.card = 5) (ho : o ∈ S) (hi : i ∈ S.erase o)
    (hj : j ∈ (S.erase o).erase i) (hk : k ∈ (S.erase o).erase i) (jk : j ≠ k) :
    ∃ l ∈ (S.erase o).erase i, l ≠ j ∧ l ≠ k ∧
      ∀ a ∈ S, a = o ∨ a = i ∨ a = j ∨ a = k ∨ a = l := by
  have m := mem_erase.mpr ⟨Ne.symm jk,hk⟩
  have cnt : ((((S.erase o).erase i).erase j).erase k).card = 1 := by
    rw [card_erase_of_mem m,card_erase_of_mem hj,card_erase_of_mem hi,card_erase_of_mem ho,sz]
  obtain ⟨l,eq⟩ := card_eq_one.mp cnt
  have e := mem_erase.mp (eq.symm ▸ mem_singleton_self l :
    l ∈ (((S.erase o).erase i).erase j).erase k)
  refine ⟨l,(mem_erase.mp e.2).2,(mem_erase.mp e.2).1,e.1,?_⟩
  intro a ha
  by_contra! bad
  exact bad.2.2.2.2 (mem_singleton.mp (eq ▸ mem_erase.mpr ⟨bad.2.2.2.1,
    mem_erase.mpr ⟨bad.2.2.1,mem_erase.mpr ⟨bad.2.1,mem_erase.mpr ⟨bad.1,ha⟩⟩⟩⟩))

lemma two_centres (hp : AlgebraicGeneric p) (sz : S.card = 5) (ho : o ∈ S) (hi : i ∈ S.erase o)
    (m : u ∈ mark p S) (c : ∀ a ∈ S, rate p u o a = 0)
    (d : ∀ a ∈ S, rate p u i a = 0) : u ∈ flex p (pairs S) := by
  apply (mem_flex (Subset.refl _)).mpr
  rintro ⟨j,k⟩ e
  obtain ⟨mem,lt⟩ := mem_filter.mp e
  obtain ⟨hj,hk⟩ := mem_product.mp mem
  change j ∈ S at hj
  change k ∈ S at hk
  change j < k at lt
  change rate p u j k = 0
  by_cases jo : j = o
  · subst j; exact c _ hk
  by_cases ko : k = o
  · subst k; exact flip_zero.mpr (c _ hj)
  by_cases ji : j = i
  · subst j; exact d _ hk
  by_cases ki : k = i
  · subst k; exact flip_zero.mpr (d _ hj)
  obtain ⟨l,hl,lj,lk,all⟩ := third_label sz ho hi
    (mem_erase.mpr ⟨ji,mem_erase.mpr ⟨jo,hj⟩⟩) (mem_erase.mpr ⟨ki,mem_erase.mpr ⟨ko,hk⟩⟩) lt.ne
  obtain ⟨x,hx⟩ := m l (mem_erase.mp (mem_erase.mp hl).2).2
  let w := Function.update u l x
  have change_l (a) (ha : a ∈ S) : rate p w l a = 0 := by
    by_cases t : a = l
    · subst a; exact rate_self _ _ _
    simpa [rate,w,t] using hx _ ha
  have fixed := missing_edge (u := w) hp sz e
  suffices rate p w j k = 0 by simpa [rate,w,lj.symm,lk.symm] using this
  apply fixed
  rintro ⟨a,b⟩ f ne
  obtain ⟨h,ab⟩ := mem_filter.mp f
  obtain ⟨ha,hb⟩ := mem_product.mp h
  change a < b at ab
  change rate p w a b = 0
  by_cases al : a = l
  · subst a; exact change_l _ hb
  by_cases bl : b = l
  · subst b; exact flip_zero.mpr (change_l _ ha)
  rw [show rate p w a b = rate p u a b by simp [rate,w,al,bl]]
  rcases all a ha with rfl|rfl|rfl|rfl|rfl
  · exact c _ hb
  · exact d _ hb
  · rcases all b hb with rfl|rfl|rfl|rfl|rfl
    · exact flip_zero.mpr (c _ ha)
    · exact flip_zero.mpr (d _ ha)
    · exact rate_self _ _ _
    · exact (ne rfl).elim
    · contradiction
  · rcases all b hb with rfl|rfl|rfl|rfl|rfl
    · exact flip_zero.mpr (c _ ha)
    · exact flip_zero.mpr (d _ ha)
    · exact (lt_asymm ab lt).elim
    · exact rate_self _ _ _
    · contradiction
  · contradiction

lemma marked_le (hp : AlgebraicGeneric p) (sz : S.card = 5) (ho : o ∈ S)
    (c : Centre p S o M) (m : M ≤ mark p S)
    (hi : i ∈ S.erase o) (hj : j ∈ (S.erase o).erase i)
    (hk : k ∈ (S.erase o).erase i) (jk : j ≠ k) :
    width p S M ≤ cost p M (bar i j ∪ bar i k) := by
  apply cost_le
  intro u hu
  have h := hu.2
  rw [flex_union (pairs_mono (subset_univ _)) (pairs_mono (subset_univ _))] at h
  have z : ∀ a ∈ S, rate p u o a = 0 := fun a ha => c a ha ⟨u,hu.1⟩
  apply two_centres hp sz ho hi (m hu.1) z
  obtain ⟨l,hl,_,_,all⟩ := third_label sz ho hi hj hk jk
  have rest (b) (hb : b ∈ S.erase l) : rate p u i b = 0 := by
    obtain ⟨bl,bs⟩ := mem_erase.mp hb
    rcases all b bs with rfl|rfl|rfl|rfl|rfl
    · exact flip_zero.mpr (z _ (mem_erase.mp hi).2)
    · exact rate_self _ _ _
    · exact mem_bar.mp h.1
    · exact mem_bar.mp h.2
    · contradiction
  intro b hb
  by_cases e : b = l
  · subst b
    exact correct_force hp sz (m hu.1 i (mem_erase.mp hi).2)
      (mem_erase.mp (mem_erase.mp hl).2).2 rest
  exact rest b (mem_erase.mpr ⟨e,hb⟩)

lemma pair_bound (p : Config n 2) (M : Submodule ℝ (Config n 3)) (i j k l : Fin n) :
    cost p M (bar i j ∪ bar k l) ≤ 2 := by
  rw [bar_sum]
  have a := (cost_card p M (bar i j)).trans (bar_card i j)
  have b := (cost_card p (M ⊓ flex p (bar i j)) (bar k l)).trans (bar_card k l)
  omega

lemma marked_bound_two (hp : AlgebraicGeneric p) (sz : S.card = 5) (ho : o ∈ S)
    (c : Centre p S o M) (m : M ≤ mark p S) : width p S M ≤ 2 := by
  have num : (S.erase o).card = 4 := by rw [card_erase_of_mem ho,sz]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S.erase o).card by omega)
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < ((S.erase o).erase i).card by
    rw [card_erase_of_mem hi,num]; decide)
  exact (marked_le hp sz ho c m hi hj hk jk).trans (pair_bound _ _ _ _ _ _)

lemma marked_live (hp : AlgebraicGeneric p) (sz : S.card = 5) (ho : o ∈ S)
    (c : Centre p S o M) (m : M ≤ mark p S) (wide : 2 ≤ width p S M)
    (hi : i ∈ S.erase o) (hj : j ∈ (S.erase o).erase i) : Pattern.Live (rv p M) i j := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (((S.erase o).erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi,card_erase_of_mem ho,sz]; decide)
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  have a := wide.trans (marked_le hp sz ho c m hi hj hk kj.symm)
  obtain ⟨_,x,b,_⟩ := apart_cost.mp (le_antisymm (pair_bound _ _ _ _ _ _) a)
  exact ⟨x,b⟩

end Rigidity.E3.Cofactor
