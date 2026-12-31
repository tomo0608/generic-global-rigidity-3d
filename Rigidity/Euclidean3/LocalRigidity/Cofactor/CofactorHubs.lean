module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorWidth
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorCross

@[expose] public section

/-! Two independent rates must meet. This forces a fixed centre and
correctability of every velocity in the exceptional five-spoke case. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


lemma Weak.dis (w : Weak p N v M 4) (hp : AlgebraicGeneric p) (size : N.card = 5)
    (i : Fin n) (hi : i ∈ N) (j : Fin n) (hj : j ∈ N) (k : Fin n) (hk : k ∈ N)
    (l : Fin n) (hl : l ∈ N) (dis : Disjoint ({i,j} : Finset _) {k,l}) :
    ¬ Apart (rv p M) i j k l := by
  rintro ⟨⟨x,z,nz⟩,y,ny,_⟩
  have ij : i ≠ j := by rintro rfl; exact ny (rate_self _ _ _)
  have kl : k ≠ l := by rintro rfl; exact nz (rate_self _ _ _)
  have ik : i ≠ k := fun e => disjoint_left.mp dis (by simp : i ∈ ({i,j} : Finset _)) (by simp [e])
  have il : i ≠ l := fun e => disjoint_left.mp dis (by simp : i ∈ ({i,j} : Finset _)) (by simp [e])
  have jk : j ≠ k := fun e => disjoint_left.mp dis (by simp : j ∈ ({i,j} : Finset _)) (by simp [e])
  have jl : j ≠ l := fun e => disjoint_left.mp dis (by simp : j ∈ ({i,j} : Finset _)) (by simp [e])
  have sm : ({i,j,k,l} : Finset _).card < N.card := by simp [ij,ik,il,jk,jl,kl,size]
  obtain ⟨m,hm,nm⟩ := not_subset.mp (fun h => not_le_of_gt sm (card_le_card h))
  simp only [mem_insert,mem_singleton,not_or] at nm
  have sz : ({i,j,k,l,m} : Finset _).card = 5 := by
    simp [ij,ik,il,jk,jl,kl,Ne.symm nm.1,Ne.symm nm.2.1,Ne.symm nm.2.2.1,Ne.symm nm.2.2.2]
  obtain ⟨t,a,b,c,d,na,nb,nc,nd,ea,eb,ec,ed,inj⟩ := crossing hp i j k l m sz
  have g : Good p N t := fun q h => inj q (h _ hi) (h _ hk) (h _ hm)
  exact nz ((w.line g x.property y.property hi hj ⟨a,b,na,nb,ea,eb⟩ z ny).zero hk hl
    ⟨c,d,nc,nd,ec,ed⟩)

lemma correct_force (hp : AlgebraicGeneric p) (sz : S.card = 5)
    (c : Correct p S u i) (ha : j ∈ S) (z : ∀ b ∈ S.erase j, rate p u i b = 0) :
    rate p u i j = 0 := by
  obtain ⟨x,h⟩ := c
  have e : x - u i = 0 := by
    apply good_label hp (show 4 ≤ (S.erase j).card by rw [card_erase_of_mem ha,sz]) i
    intro k hk
    have k₁ := h _ (mem_erase.mp hk).2
    have k₂ := z k hk
    rw [rate,dotProduct_sub] at k₂
    rw [dotProduct_sub] at k₁ ⊢
    linarith
  rw [sub_eq_zero.mp e] at h
  exact h _ ha

lemma Weak.hub (w : Weak p N v M 4) (hp : AlgebraicGeneric p) (size : N.card = 5)
    (wide : 2 ≤ width p N M) : ∃ i ∈ N, Pattern.Hub N (rv p M) i := by
  obtain ⟨i,hi,j,hj,m⟩ := live_pick (show 1 ≤ width p N M by omega)
  obtain ⟨k,hk,l,hl,d⟩ := extend_live wide m
  have non := mt (w.dis hp size i hi j hj k hk l hl) (not_not.mpr d)
  have h : i = k ∨ i = l ∨ j = k ∨ j = l := by
    by_contra! bad
    exact non (by simp [disjoint_left,bad.1,bad.2.1,bad.2.2.1,bad.2.2.2])
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨i,hi,j,hj,l,hl,d⟩
  · refine ⟨i,hi,j,hj,k,hk,?_⟩
    rwa [← apart_cost,show bar i k = bar k i from congrArg pairs (pair_comm _ _),apart_cost]
  · refine ⟨j,hj,i,hi,l,hl,?_⟩
    rwa [← apart_cost,show bar j i = bar i j from congrArg pairs (pair_comm _ _),apart_cost]
  refine ⟨j,hj,i,hi,k,hk,?_⟩
  rwa [← apart_cost,show bar j i = bar i j from congrArg pairs (pair_comm _ _),
    show bar j k = bar k j from congrArg pairs (pair_comm _ _),apart_cost]

def Centre (p : Config n 2) (S : Finset (Fin n)) (o : Fin n)
    (M : Submodule ℝ (Config n 3)) : Prop :=
  ∀ i ∈ S, ∀ z : M, rv p M o i z = 0

lemma Centre.sub (c : Centre p S o M) (h : K ≤ M) : Centre p S o K :=
  fun i hi z => c i hi ⟨_,h z.property⟩

lemma Weak.centred (w : Weak p N v M 4) (hp : AlgebraicGeneric p) (size : N.card = 5)
    (wide : 2 ≤ width p N M) (act : ∀ i ∈ N, 1 ≤ width p (N.erase i) M) :
    ∃ o ∈ N, Centre p N o M ∧ M ≤ mark p N := by
  have corr (i) (hi : i ∈ N) (j) (hj : j ∈ N) (k) (hk : k ∈ N)
      (d : Apart (rv p M) i j i k) (z : M) : Correct p N z.val i := by
    obtain ⟨⟨x,a,b⟩,y,c,e⟩ := d
    exact w.correct hp (by omega) z.property hi hj hk ⟨_,x.property,a,b⟩ ⟨_,y.property,c,e⟩
  obtain ⟨o,ho,c,e⟩ := pattern size (rv p M) rv_sym (fun _ _ => rate_self _ _ _) rv_mon
    (w.dis hp size) (fun i hi => live_pick (act i hi))
    (fun i hi j hj k hk d _ ha z => correct_force hp size (corr i hi j hj k hk d z) ha)
    (w.hub hp size wide)
  refine ⟨o,ho,c,?_⟩
  intro u hu i hi
  by_cases h : i = o
  · subst i; exact ⟨u o,fun j hj => c j hj ⟨u,hu⟩⟩
  have m := mem_erase.mpr ⟨h,hi⟩
  have num : 1 < ((N.erase o).erase i).card := by
    rw [card_erase_of_mem m,card_erase_of_mem ho,size]; decide
  obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp num
  exact corr i hi j (mem_erase.mp (mem_erase.mp hj).2).2 k
    (mem_erase.mp (mem_erase.mp hk).2).2 (e i m j hj k hk ne) ⟨u,hu⟩

end Rigidity.E3.Cofactor
