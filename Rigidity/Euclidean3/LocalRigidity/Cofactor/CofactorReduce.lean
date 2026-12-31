module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorReplace

@[expose] public section

/-! Replacing a star preserves a hypothetical marked configuration
in a smaller graph. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


lemma frozen_inf (p : Config n 2) (S : Finset (Fin n)) (W : Submodule ℝ (Config n 3)) :
    (W ⊓ mark p S) ⊓ flex p (pairs S) = W ⊓ flex p (pairs S) := by
  rw [inf_assoc,inf_eq_right.mpr frozen_mark]

lemma bar_balance (p : Config n 2) (S : Finset (Fin n)) (D : Pairs n)
    (M : Submodule ℝ (Config n 3)) :
    width p S M + cost p (M ⊓ flex p (pairs S)) D =
      width p S (M ⊓ flex p D) + cost p M D := balance _ _ _ _

lemma Marker.replace (h : Marker p S (W ⊓ pin p N v) o) (c : Centre p S o W)
    (e : inc p N v W + cost p (W ⊓ flex p (pairs S)) D ≤
      inc p N v (W ⊓ flex p (pairs S)) + cost p W D)
    (f : inc p N v (W ⊓ flex p (pairs S)) + cost p (W ⊓ mark p S) D ≤
      inc p N v (W ⊓ mark p S) + cost p (W ⊓ flex p (pairs S)) D) :
    Marker p S (W ⊓ flex p D) o := by
  refine ⟨h.size,h.member,c.sub inf_le_left,?_,?_⟩
  · have a := inc_balance p S N v (W ⊓ mark p S)
    have b := bar_balance p S D (W ⊓ mark p S)
    rw [frozen_inf,inf_right_comm] at a b
    have := h.wide
    omega
  have a := inc_balance p S N v W
  have b := bar_balance p S D W
  have := h.bound
  omega

lemma no_lift (hp : AlgebraicGeneric p) (cl : Clean p (V.erase v))
    (fs : F ⊆ pairs (V.erase v)) (ss : S ⊆ V.erase v) (ns : N ⊆ V.erase v)
    (small : N.card ≤ 5) (c : Centre p S o (flex p F))
    (bad : Marker p S (flex p F ⊓ pin p N v) o) : False := by
  have nv : v ∉ N := fun h => (notMem_erase v V) (ns h)
  have sv : v ∉ S := fun h => (notMem_erase v V) (ss h)
  let K := flex p F ⊓ flex p (pairs S)
  let M := flex p F ⊓ mark p S
  have km : K ≤ M := inf_le_inf_left _ frozen_mark
  have wk (d) (h : inc p N v K ≤ d) : Weak p N v K d := by
    unfold K at h ⊢
    rw [← flex_union fs (pairs_mono ss)] at h ⊢
    exact weak_plain hp (union_subset fs (pairs_mono ss)) nv h
  have low : min 3 N.card ≤ inc p N v K := radial hp nv (wk _ le_rfl).2.1
  obtain ⟨D,ds,e,f⟩ := replace_edges hp cl fs ns nv small km inf_le_left low wk
    (fun _ h => weak_of_bound hp fs sv nv h)
  have ds' := Subset.trans ds (pairs_mono ns)
  apply cl _ (union_subset fs ds') S ss o
  rw [flex_union fs ds']
  exact bad.replace c e f

lemma Marker.extend (h : Marker p S W o) (sub : M ≤ W) (eq : width p S M = width p S W) :
    Marker p S M o := by
  refine ⟨h.size,h.member,h.centre.sub sub,h.wide.trans ?_,eq.le.trans h.bound⟩
  have same : M.map (rows (pairs S) p) = W.map (rows (pairs S) p) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono sub) eq
  apply Submodule.finrank_mono
  rintro _ ⟨u,hu,rfl⟩
  have a : rows (pairs S) p u ∈ M.map (rows (pairs S) p) := by
    rw [same]
    exact ⟨u,hu.1,rfl⟩
  obtain ⟨x,xm,e⟩ := a
  have d : x - u ∈ flex p (pairs S) := LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])
  have m : x ∈ mark p S := by
    simpa using (mark p S).add_mem (frozen_mark d) hu.2
  exact ⟨x,⟨xm,m⟩,e⟩

lemma Marker.low (h : Marker p S W o) : 2 ≤ width p S W := h.wide.trans (cost_mono inf_le_left)

lemma rank_equal_flex (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V)
    (ds : D ⊆ F) (eq : cofactorRank F = cofactorRank D) : flex p F = flex p D := by
  have a := rank_null hp F
  have b := rank_null hp D
  exact Submodule.eq_of_le_of_finrank_eq (flex_anti ds fs) (by omega)

lemma Marker.spokes (h : Marker p S (flex p F) o) (hp : AlgebraicGeneric p)
    (fs : F ⊆ pairs V) (ss : S ⊆ V) (i : Fin n) (hi : i ∈ S)
    (e : Fin n × Fin n) (he : e ∈ pairs {o,i}) :
    cofactorRank (insert e F) = cofactorRank F := by
  have es := insert_subset (pairs_mono ss (bar_sub h.member hi he)) fs
  have sub : flex p F ≤ flex p (insert e F) := by
    intro u hu
    apply (mem_flex es).mpr
    intro t ht
    rcases mem_insert.mp ht with rfl|mem
    · have a : u ∈ flex p (bar o i) := mem_bar.mpr (h.centre _ hi ⟨u,hu⟩)
      exact (mem_flex (Subset.refl _)).mp a _ he
    exact (mem_flex fs).mp hu t mem
  have a := Submodule.finrank_mono sub
  have b := rank_null hp F
  have c := rank_null hp (insert e F)
  have d := rank_inc (subset_insert _ _) es
  omega

lemma Marker.leaves (h : Marker p S (flex p F) o) (hp : AlgebraicGeneric p)
    (fs : F ⊆ pairs V) (ss : S ⊆ V) (e : Fin n × Fin n) (he : e ∈ pairs (S.erase o)) :
    cofactorRank F < cofactorRank (insert e F) := by
  obtain ⟨mem,lt⟩ := mem_filter.mp he
  obtain ⟨hi,hj⟩ := mem_product.mp mem
  obtain ⟨x,nz⟩ := marked_live hp h.size h.member (h.centre.sub inf_le_left)
    inf_le_right h.wide hi (mem_erase.mpr ⟨lt.ne.symm,hj⟩)
  have es := insert_subset (pairs_mono (Subset.trans (erase_subset _ _) ss) he) fs
  exact rank_strict hp (subset_insert _ _) es x.property.1
    (fun a => nz ((mem_flex es).mp a _ (mem_insert_self _ _)))

end Rigidity.E3.Cofactor
