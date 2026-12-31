module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorSpokes

@[expose] public section

/-! Replacement of a vertex with at most five neighbours by up
to two old edges, keeping the two dimension inequalities. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


structure Marker (p : Config n 2) (S : Finset (Fin n))
    (W : Submodule ℝ (Config n 3)) (o : Fin n) : Prop where
  size : S.card = 5
  member : o ∈ S
  centre : Centre p S o W
  wide : 2 ≤ width p S (W ⊓ mark p S)
  bound : width p S W ≤ 4

def Clean (p : Config n 2) (V : Finset (Fin n)) : Prop :=
  ∀ F ⊆ pairs V, ∀ S ⊆ V, ∀ o, ¬ Marker p S (flex p F) o

lemma pair_replace (hp : AlgebraicGeneric p) (cl : Clean p V)
    (fs : F ⊆ pairs V) (ns : N ⊆ V) (sz : N.card = 5)
    (km : K ≤ M) (mw : M ≤ flex p F) (large : 1 ≤ width p N K)
    (w : Weak p N v M 4) (high : 5 ≤ inc p N v (flex p F)) :
    ∃ D ⊆ pairs N, cost p (flex p F) D = 2 ∧ cost p M D = 1 ∧
      cost p K D = 1 ∧ D.card ≤ 2 := by
  by_cases t : Transfer p N K M (flex p F)
  · have wide := t.apart km mw large (by have := inc_bound hp w.1 (flex p F); omega)
    have act := t.only km mw large (inc_act hp w.1 high)
    obtain ⟨o,ho,c,m⟩ := w.centred hp sz wide act
    have a : Centre p N o (flex p F) := fun _ hi => t.fix km mw large ho hi (c _ hi)
    exact (cl F fs N ns o ⟨sz,ho,a,wide.trans (cost_mono (le_inf mw m)),
      t.bound km mw large w hp sz ho a m⟩).elim
  unfold Transfer at t
  push_neg at t
  obtain ⟨i,hi,j,hj,e,k,hk,l,hl,d,bad⟩ := t
  let D := bar i j ∪ bar k l
  have lo : 1 ≤ cost p K D := by
    unfold D
    rw [bar_sum,bar_cost e]
    omega
  have hi' : cost p M D ≤ 1 := by
    have a : cost p M D ≠ 2 := fun h => bad (apart_cost.mp h)
    have b : cost p M D ≤ 2 := pair_bound _ _ _ _ _ _
    omega
  have a := cost_mono (p := p) (D := D) km
  exact ⟨D,union_subset (bar_sub hi hj) (bar_sub hk hl),apart_cost.mpr d,by omega,by omega,
    (card_union_le _ _).trans (Nat.add_le_add (bar_card _ _) (bar_card _ _))⟩

lemma pick_old_edges (high : 4 ≤ inc p N v W) (small : inc p N v W ≤ 5)
    (hp : AlgebraicGeneric p) (no : v ∉ N) :
    ∃ D ⊆ pairs N, cost p W D + 3 = inc p N v W ∧ D.card ≤ cost p W D := by
  have b := inc_bound hp no W
  obtain ⟨i,hi,j,hj,e⟩ := live_pick (show 1 ≤ width p N W by omega)
  by_cases h : inc p N v W = 4
  · exact ⟨bar i j,bar_sub hi hj,by rw [bar_cost e,h],by rw [bar_cost e]; exact bar_card _ _⟩
  obtain ⟨k,hk,l,hl,d⟩ := extend_live (show 2 ≤ width p N W by omega) e
  exact ⟨_,union_subset (bar_sub hi hj) (bar_sub hk hl),by rw [apart_cost.mpr d]; omega,
    by rw [apart_cost.mpr d]; exact (card_union_le _ _).trans (Nat.add_le_add (bar_card _ _) (bar_card _ _))⟩

lemma zero_on (h : width p N M = 0) (sub : D ⊆ pairs N) : cost p M D = 0 :=
  cost_zero.mpr ((cost_zero.mp h).trans (flex_anti sub (Subset.refl _)))

lemma replace_edges (hp : AlgebraicGeneric p) (cl : Clean p V) (fs : F ⊆ pairs V)
    (ns : N ⊆ V) (nv : v ∉ N) (small : N.card ≤ 5)
    (km : K ≤ M) (mw : M ≤ flex p F) (low : min 3 N.card ≤ inc p N v K)
    (wk : ∀ d, inc p N v K ≤ d → Weak p N v K d)
    (wm : ∀ d, inc p N v M ≤ d → Weak p N v M d) :
    ∃ D ⊆ pairs N,
      inc p N v (flex p F) + cost p K D ≤ inc p N v K + cost p (flex p F) D ∧
      inc p N v K + cost p M D ≤ inc p N v M + cost p K D := by
  have a := inc_mono (p := p) (N := N) (v := v) km
  have b := inc_mono (p := p) (N := N) (v := v) mw
  have c := inc_le p N v (flex p F)
  by_cases e : inc p N v (flex p F) ≤ inc p N v K
  · refine ⟨∅,empty_subset _,?_⟩
    have z (X) : cost p X ∅ = 0 := Nat.eq_zero_of_le_zero (cost_card _ _ _)
    simp only [z,add_zero]
    exact ⟨e,a⟩
  have big : 4 ≤ N.card := by omega
  have high : 4 ≤ inc p N v (flex p F) := by omega
  by_cases four : inc p N v K = 4
  · have large : 1 ≤ width p N K := by have := inc_bound hp nv K; omega
    by_cases m : inc p N v M = 4
    · obtain ⟨D,ds,x,y,z,_⟩ := pair_replace hp cl fs ns (by omega) km mw large
        (wm 4 m.le) (by omega)
      exact ⟨D,ds,by omega,by omega⟩
    obtain ⟨D,ds,x,y,z,s⟩ := pair_replace hp cl fs ns (by omega) le_rfl (km.trans mw)
      large (wk 4 four.le) (by omega)
    have := cost_card p M D
    exact ⟨D,ds,by omega,by omega⟩
  have fix := weak_low hp (wk 3 (by omega)) big
  by_cases m : inc p N v M = inc p N v (flex p F)
  · obtain ⟨D,ds,x,y⟩ := pick_old_edges high (by omega) hp nv
    have := zero_on fix ds
    have := cost_card p M D
    exact ⟨D,ds,by omega,by omega⟩
  by_cases h : inc p N v M = 4
  · have large : 1 ≤ width p N M := by have := inc_bound hp nv M; omega
    obtain ⟨D,ds,x,y,z,_⟩ := pair_replace hp cl fs ns (by omega) le_rfl mw large
      (wm 4 h.le) (by omega)
    have := zero_on fix ds
    exact ⟨D,ds,by omega,by omega⟩
  obtain ⟨D,ds,x,y⟩ := pick_old_edges high (by omega) hp nv
  have z := zero_on fix ds
  have t := zero_on (weak_low hp (wm 3 (by omega)) big) ds
  exact ⟨D,ds,by omega,by omega⟩

end Rigidity.E3.Cofactor
