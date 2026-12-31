module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMark

@[expose] public section

/-! If no pair can be used to replace a five-spoke star, two
opposite pairs of leaf edges are parallel in the old rate space. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


def Transfer (p : Config n 2) (S : Finset (Fin n))
    (K M W : Submodule ℝ (Config n 3)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Pattern.Live (rv p K) i j →
    ∀ k ∈ S, ∀ l ∈ S, Apart (rv p W) i j k l → Apart (rv p M) i j k l

lemma live_mono (h : K ≤ W) (m : Pattern.Live (rv p K) i j) : Pattern.Live (rv p W) i j := by
  obtain ⟨z,nz⟩ := m
  exact ⟨⟨_,h z.property⟩,nz⟩

lemma Transfer.fix (t : Transfer p S K M W) (km : K ≤ M) (mw : M ≤ W) (large : 1 ≤ width p S K)
    (hk : k ∈ S) (hl : l ∈ S) (z : ∀ x, rv p M k l x = 0) :
    ∀ y, rv p W k l y = 0 := by
  obtain ⟨i,hi,j,hj,m⟩ := live_pick large
  by_contra! bad
  obtain ⟨y,nz⟩ := bad
  have a : Pattern.Live (rv p W) k l := ⟨y,nz⟩
  by_cases d : Apart (rv p W) i j k l
  · obtain ⟨⟨x,_,e⟩,_⟩ := t _ hi _ hj m _ hk _ hl d
    exact e (z x)
  have r := rv_mon _ _ _ _ (live_mono (km.trans mw) m) a d
  obtain ⟨x,n⟩ := m
  exact n ((r ⟨_,mw (km x.property)⟩).mpr (z ⟨_,km x.property⟩))

lemma Transfer.apart (t : Transfer p S K M W) (km : K ≤ M) (mw : M ≤ W)
    (large : 1 ≤ width p S K) (wide : 2 ≤ width p S W) : 2 ≤ width p S M := by
  obtain ⟨i,hi,j,hj,m⟩ := live_pick large
  obtain ⟨k,hk,l,hl,d⟩ := extend_live wide (live_mono (km.trans mw) m)
  have eq := apart_cost.mpr (t _ hi _ hj m _ hk _ hl d)
  rw [← eq]
  exact cost_le ((inf_le_right (a := M)).trans (flex_anti
    (union_subset (bar_sub hi hj) (bar_sub hk hl)) (Subset.refl _)))

lemma Transfer.only (t : Transfer p S K M W) (km : K ≤ M) (mw : M ≤ W)
    (large : 1 ≤ width p S K) (act : ∀ i ∈ S, 1 ≤ width p (S.erase i) W) :
    ∀ i ∈ S, 1 ≤ width p (S.erase i) M := by
  intro i hi
  by_contra! bad
  have a := cost_zero.mp (show width p (S.erase i) M = 0 by omega)
  obtain ⟨k,hk,l,hl,y,nz⟩ := live_pick (act _ hi)
  exact nz (t.fix km mw large (mem_erase.mp hk).2 (mem_erase.mp hl).2
    (fun x => mem_clique.mp (a x.property) _ hk _ hl) y)

lemma marked_two_live (hp : AlgebraicGeneric p) (sz : S.card = 5) (ho : o ∈ S)
    (c : Centre p S o K) (m : K ≤ mark p S) (large : 1 ≤ width p S K) :
    ∃ i ∈ S.erase o, ∃ j ∈ (S.erase o).erase i, ∃ k ∈ (S.erase o).erase i, j ≠ k ∧
      Pattern.Live (rv p K) i j ∧ Pattern.Live (rv p K) i k := by
  obtain ⟨i,hi,j,hj,x,nz⟩ := live_pick large
  have io : i ≠ o := by rintro rfl; exact nz (c _ hj x)
  have jo : j ≠ o := by rintro rfl; exact nz (flip_zero.mpr (c _ hi x))
  have ji : j ≠ i := by rintro rfl; exact nz (rate_self _ _ _)
  have ex : ∃ k ∈ S.erase j, rv p K i k x ≠ 0 := by
    by_contra! bad
    exact nz (correct_force hp sz (m x.property i hi) hj bad)
  obtain ⟨k,hk,e⟩ := ex
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  have ko : k ≠ o := by rintro rfl; exact e (flip_zero.mpr (c _ hi x))
  have ki : k ≠ i := by rintro rfl; exact e (rate_self _ _ _)
  exact ⟨i,mem_erase.mpr ⟨io,hi⟩,j,mem_erase.mpr ⟨ji,mem_erase.mpr ⟨jo,hj⟩⟩,k,
    mem_erase.mpr ⟨ki,mem_erase.mpr ⟨ko,hk⟩⟩,kj.symm,⟨x,nz⟩,⟨x,e⟩⟩

lemma Transfer.bound (t : Transfer p S K M W) (km : K ≤ M) (mw : M ≤ W)
    (large : 1 ≤ width p S K) (w : Weak p S v M 4) (hp : AlgebraicGeneric p)
    (sz : S.card = 5) (ho : o ∈ S) (c : Centre p S o W) (m : M ≤ mark p S) :
    width p S W ≤ 4 := by
  obtain ⟨i,hi,j,hj,k,hk,jk,x,y⟩ :=
    marked_two_live hp sz ho (c.sub (km.trans mw)) (km.trans m) large
  obtain ⟨l,hl,_,_,all⟩ := third_label sz ho hi hj hk jk
  have is := (mem_erase.mp hi).2
  have js := (mem_erase.mp (mem_erase.mp hj).2).2
  have ks := (mem_erase.mp (mem_erase.mp hk).2).2
  have ls := (mem_erase.mp (mem_erase.mp hl).2).2
  let D := (bar i j ∪ bar i k) ∪ (bar i l ∪ bar j k)
  have bound : cost p W D ≤ 4 := by
    unfold D
    rw [add_cost (union_subset (bar_sub is js) (bar_sub is ks))
      (union_subset (bar_sub is ls) (bar_sub js ks))]
    exact Nat.add_le_add (pair_bound _ _ _ _ _ _) (pair_bound _ _ _ _ _ _)
  refine le_trans (cost_le ?_) bound
  intro u hu
  obtain ⟨uw,f⟩ := hu
  unfold D at f
  rw [flex_union (union_subset (bar_sub is js) (bar_sub is ks))
    (union_subset (bar_sub is ls) (bar_sub js ks)),
    flex_union (bar_sub is js) (bar_sub is ks),flex_union (bar_sub is ls) (bar_sub js ks)] at f
  have fi (a) (ha : a ∈ S) : rate p u i a = 0 := by
    rcases all a ha with rfl|rfl|rfl|rfl|rfl
    · exact flip_zero.mpr (c _ is ⟨_,uw⟩)
    · exact rate_self _ _ _
    · exact mem_bar.mp f.1.1
    · exact mem_bar.mp f.1.2
    · exact mem_bar.mp f.2.1
  apply mem_clique.mpr
  intro a ha b hb
  by_cases ai : a = i
  · subst a; exact fi _ hb
  by_cases bi : b = i
  · subst b; exact flip_zero.mpr (fi _ ha)
  by_contra bad
  have hit (r) (hr : r ∈ S) (e : Pattern.Live (rv p K) i r) : a = r ∨ b = r := by
    by_contra! dis
    have d := apart_cost.mp ((two_cost (live_mono (km.trans mw) e)).mpr
      (show ∃ z, rv p W i r z = 0 ∧ rv p W a b z ≠ 0 from ⟨⟨u,uw⟩,fi r hr,bad⟩))
    exact w.dis hp sz _ is _ hr _ ha _ hb
      (by simp [disjoint_left,Ne.symm ai,Ne.symm bi,Ne.symm dis.1,Ne.symm dis.2])
      (t _ is _ hr e _ ha _ hb d)
  have z := mem_bar.mp f.2.2
  rcases hit j js x with rfl|rfl <;> rcases hit k ks y with rfl|rfl
  · contradiction
  · exact bad z
  · exact bad (flip_zero.mpr z)
  contradiction

end Rigidity.E3.Cofactor
