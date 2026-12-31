module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorParallel
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorRadial

@[expose] public section

/-! Dimension accounting for a star and its old neighbourhood. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


abbrev inc (p : Config n 2) (N : Finset (Fin n)) (v : Fin n)
    (M : Submodule ℝ (Config n 3)) := finrank ℝ (M.map (incident N v p))

abbrev pin (p : Config n 2) (N : Finset (Fin n)) (v : Fin n) :=
  LinearMap.ker (incident N v p)

lemma inc_mono (a : K ≤ M) : inc p N v K ≤ inc p N v M :=
  Submodule.finrank_mono (Submodule.map_mono a)

lemma inc_le (p : Config n 2) (N : Finset (Fin n)) (v : Fin n)
    (M : Submodule ℝ (Config n 3)) : inc p N v M ≤ N.card := by
  simpa using Submodule.finrank_le (M.map (incident N v p))

lemma mem_pin : u ∈ pin p N v ↔ ∀ i ∈ N, rate p u v i = 0 :=
  ⟨fun h i hi => congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩,
   fun h => LinearMap.mem_ker.mpr (funext fun i => h i i.property)⟩

lemma balance {A : Type} [AddCommGroup A] [Module ℝ A] (L : Config n 3 →ₗ[ℝ] A)
    (p : Config n 2) (S : Finset (Fin n)) (M : Submodule ℝ (Config n 3)) :
    width p S M + finrank ℝ ((M ⊓ flex p (pairs S) : Submodule ℝ (Config n 3)).map L) =
      width p S (M ⊓ LinearMap.ker L) + finrank ℝ (M.map L) := by
  have a := map_null M L
  have b := map_null (M ⊓ flex p (pairs S)) L
  have c := cost_dim p M (pairs S)
  have d := cost_dim p (M ⊓ LinearMap.ker L) (pairs S)
  rw [inf_right_comm] at b
  unfold width
  omega

lemma inc_balance (p : Config n 2) (S N : Finset (Fin n)) (v : Fin n)
    (M : Submodule ℝ (Config n 3)) :
    width p S M + inc p N v (M ⊓ flex p (pairs S)) =
      width p S (M ⊓ pin p N v) + inc p N v M :=
  balance _ _ _ _

lemma inc_bound (hp : AlgebraicGeneric p) (no : v ∉ N) (M : Submodule ℝ (Config n 3)) :
    inc p N v M ≤ width p N M + 3 := by
  by_cases big : 3 ≤ N.card
  · have h := inc_balance p N N v M
    have a := inc_mono (p := p) (N := N) (v := v) (inf_le_right (a := M) (b := flex p (pairs N)))
    have eq : flex p (pairs (insert v N)) ≤ flex p (pairs N) ⊓ pin p N v := by
      intro u hu
      have r := mem_clique.mp hu
      exact ⟨mem_clique.mpr (fun _ hi _ hj => r _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)),
        mem_pin.mpr (fun _ hi => r _ (mem_insert_self _ _) _ (mem_insert_of_mem hi))⟩
    have limit := Submodule.finrank_mono eq
    have d := map_null (flex p (pairs N)) (incident N v p)
    have e := rank_null hp (pairs N)
    have f := rank_null hp (pairs (insert v N))
    have g := clique_full big
    have k := clique_upper (show 3 ≤ (insert v N).card by rw [card_insert_of_notMem no]; omega)
    rw [card_insert_of_notMem no] at k
    unfold inc at h a ⊢
    unfold pin at limit
    omega
  have := inc_le p N v M
  omega

lemma inc_act (hp : AlgebraicGeneric p) (no : v ∉ N) (high : 5 ≤ inc p N v W) :
    ∀ i ∈ N, 1 ≤ width p (N.erase i) W := by
  intro i hi
  have a := inc_bound hp (fun m : v ∈ N.erase i => no (mem_erase.mp m).2) W
  have b := map_null W (incident N v p)
  have c := map_null W (incident (N.erase i) v p)
  have d := cost_dim p (W ⊓ pin p (N.erase i) v) (bar v i)
  have e := (cost_card p (W ⊓ pin p (N.erase i) v) (bar v i)).trans (bar_card v i)
  have h : (W ⊓ pin p (N.erase i) v) ⊓ flex p (bar v i) ≤ W ⊓ pin p N v := by
    intro u hu
    refine ⟨hu.1.1,mem_pin.mpr fun j hj => ?_⟩
    by_cases ij : j = i
    · subst j; exact mem_bar.mp hu.2
    exact mem_pin.mp hu.1.2 _ (mem_erase.mpr ⟨ij,hj⟩)
  have z := Submodule.finrank_mono h
  unfold inc at high a
  unfold pin at z d e
  omega

lemma graph_pin {G : Graph n} (p : Config n 2) (hv : v ∈ V) :
    flex p (edges G V) = flex p (edges G (V.erase v)) ⊓ pin p (nbr G V v) v := by
  have ev : edges G V ⊆ pairs V := filter_subset _ _
  have es : edges G (V.erase v) ⊆ edges G V := filter_subset_filter _ (pairs_mono (erase_subset _ _))
  apply le_antisymm
  · refine le_inf (flex_anti es ev) ?_
    intro u hu
    apply mem_pin.mpr
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    have z := (mem_flex ev).mp hu
    rcases lt_or_gt_of_ne h.ne with l|l
    · exact z (v,i) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv,m⟩,l⟩,h⟩)
    exact flip_zero.mpr (z (i,v) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨m,hv⟩,l⟩,h.symm⟩))
  intro u hu
  apply (mem_flex ev).mpr
  rintro ⟨a,b⟩ e
  obtain ⟨m,h⟩ := mem_filter.mp e
  obtain ⟨r,l⟩ := mem_filter.mp m
  obtain ⟨ha,hb⟩ := mem_product.mp r
  change G.Adj a b at h
  by_cases av : a = v
  · subst a; exact mem_pin.mp hu.2 b (mem_filter.mpr ⟨hb,h⟩)
  by_cases bv : b = v
  · subst b; exact flip_zero.mpr (mem_pin.mp hu.2 a (mem_filter.mpr ⟨ha,h.symm⟩))
  exact (mem_flex (Subset.trans es ev)).mp hu.1 (a,b) (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨av,ha⟩,mem_erase.mpr ⟨bv,hb⟩⟩,l⟩,h⟩)

lemma graph_cost {G : Graph n} (hp : AlgebraicGeneric p) (hv : v ∈ V) :
    cofactorRank (edges G V) = cofactorRank (edges G (V.erase v)) +
      inc p (nbr G V v) v (flex p (edges G (V.erase v))) := by
  have a := rank_null hp (edges G V)
  rw [graph_pin p hv] at a
  have b := rank_null hp (edges G (V.erase v))
  have c := map_null (flex p (edges G (V.erase v))) (incident (nbr G V v) v p)
  unfold pin at a
  unfold inc
  omega

lemma weak_plain {d : ℕ} (hp : AlgebraicGeneric p) (fs : F ⊆ pairs (V.erase v))
    (no : v ∉ N) (h : inc p N v (flex p F) ≤ d) : Weak p N v (flex p F) d := by
  have m : flex p F ⊓ mark p ∅ = flex p F := inf_eq_left.mpr fun _ _ _ e => (notMem_empty _ e).elim
  rw [← m] at h ⊢
  exact weak_of_bound hp fs (notMem_empty _) no h

lemma weak_low (hp : AlgebraicGeneric p) (w : Weak p N v M 3) (big : 4 ≤ N.card) :
    width p N M = 0 :=
  cost_zero.mpr fun _ h => mem_clique.mpr fun _ hi _ hj => w.fix hp big h hi hj

end Rigidity.E3.Cofactor
