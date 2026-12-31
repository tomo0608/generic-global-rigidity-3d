module

public import Rigidity.FreeAction
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open Filter Topology SimpleGraph Set
noncomputable section
namespace Rigidity
variable {n : ℕ} {G : Graph n} {x : Config n 2} {p : ℝ}

def puncturedFiber (e : Edge G) (p : ℝ) (x : Config n 2) (o : Fin n) :=
  {y : Config n 2 | Equivalent (G.deleteEdges {s(src e,dst e)}) p x y ∧
    y o = x o ∧ ¬ Congruent p x y}

lemma restore_edge (e : Edge G) {y : Config n 2}
    (h : Equivalent (G.deleteEdges {s(src e,dst e)}) p x y)
    (eq : measurements G p y e = measurements G p x e) : Equivalent G p x y := by
  apply equivalent_of_measurements
  funext f
  by_cases he : f = e
  · rwa [he]
  exact (h _ _ (deleteEdges_adj.mpr ⟨f.property.2,fun a => he (edge_inj a)⟩)).symm

lemma straddle {f : ℝ → ℝ} {w : ℝ} (hd : HasDerivAt f w 0) (hw : w ≠ 0) :
    (∃ᶠ t in 𝓝 (0:ℝ), f t < f 0) ∧ (∃ᶠ t in 𝓝 (0:ℝ), f 0 < f t) := by
  constructor
  · intro h
    have m : IsLocalMin f 0 := h.mono fun _ a => not_lt.mp a
    exact hw (hd.deriv.symm.trans m.deriv_eq_zero)
  · intro h
    have m : IsLocalMax f 0 := h.mono fun _ a => not_lt.mp a
    exact hw (hd.deriv.symm.trans m.deriv_eq_zero)

theorem deleted_edge_sides (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (hg : Global G p x) (e : Edge G)
    (bad : ¬ Packs (G.deleteEdges {s(src e,dst e)}) 2) (o : Fin n) :
    ∀ U ∈ 𝓝 x, ∃ a ∈ U ∩ puncturedFiber e p x o, ∃ b ∈ U ∩ puncturedFiber e p x o,
      measurements G p a e < measurements G p x e ∧
      measurements G p x e < measurements G p b e := by
  obtain ⟨c,w,h0,ct,pin,eq,der,nz⟩ := deleted_edge_motion hn hp hne hx hg e bad o
  intro U hU
  have mem : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ U :=
    ct.preimage_mem_nhds (by rwa [h0])
  obtain ⟨lo,hi⟩ := straddle der nz
  obtain ⟨t,lt,ht,mt⟩ := (lo.and_eventually (eq.and mem)).exists
  obtain ⟨s,gt,hs,ms⟩ := (hi.and_eventually (eq.and mem)).exists
  simp only [h0] at lt gt
  exact ⟨c t,⟨mt,ht,pin t,fun h => lt.ne (h.pair _ _)⟩,
    c s,⟨ms,hs,pin s,fun h => gt.ne' (h.pair _ _)⟩,lt,gt⟩

theorem arc_obstruction (hp : 1 < p) (hg : Global G p x) (e : Edge G) (o : Fin n)
    {S : Set (Config n 2)} (sub : S ⊆ puncturedFiber e p x o)
    {a b : Config n 2} (ha : a ∈ S) (hb : b ∈ S)
    (lo : measurements G p a e ≤ measurements G p x e)
    (hi : measurements G p x e ≤ measurements G p b e) :
    ¬ IsPreconnected S := by
  intro conn
  have cont : Continuous (fun y : Config n 2 => measurements G p y e) := by
    unfold measurements measureP
    apply continuous_finsetSum
    intro k _
    apply Continuous.rpow_const _ (fun _ => .inr (by linarith))
    fun_prop
  obtain ⟨y,hy,eq⟩ := conn.intermediate_value ha hb cont.continuousOn ⟨lo,hi⟩
  exact (sub hy).2.2 (hg y (restore_edge e (sub hy).1 eq))


/-- The two endpoints may be chosen up to ambient congruence. -/
def Bypass (e : Edge G) (p : ℝ) (x : Config n 2) (o : Fin n) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ a ∈ U ∩ puncturedFiber e p x o, ∀ b ∈ U ∩ puncturedFiber e p x o,
    ∃ S ⊆ puncturedFiber e p x o, IsPreconnected S ∧
      (∃ y ∈ S, Congruent p a y) ∧ (∃ z ∈ S, Congruent p b z)

theorem no_bypass (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (hg : Global G p x) (e : Edge G)
    (bad : ¬ Packs (G.deleteEdges {s(src e,dst e)}) 2) (o : Fin n) :
    ¬ Bypass e p x o := by
  rintro ⟨U,hU,join⟩
  obtain ⟨a,ha,b,hb,lo,hi⟩ := deleted_edge_sides hn hp hne hx hg e bad o U hU
  obtain ⟨S,sub,conn,⟨y,hy,cy⟩,z,hz,cz⟩ := join a ha b hb
  have ya : measurements G p y e = measurements G p a e := cy.pair _ _
  have zb : measurements G p z e = measurements G p b e := cz.pair _ _
  exact arc_obstruction hp hg e o sub hy hz (ya.le.trans lo.le) (hi.le.trans zb.ge) conn

theorem redundancy_of_bypass (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (hg : Global G p x)
    (join : ∀ e : Edge G, ¬ Packs (G.deleteEdges {s(src e,dst e)}) 2 →
      ∃ o, Bypass e p x o) : TwoConnected G ∧ Redundant G 2 := by
  obtain ⟨two,pack⟩ := global_necessary_plane hn hp hne hx hg
  refine ⟨two,pack,?_⟩
  have del (e : Edge G) : Packs (G.deleteEdges {s(src e,dst e)}) 2 := by
    by_contra bad
    obtain ⟨o,b⟩ := join e bad
    exact no_bypass hn hp hne hx hg e bad o b
  intro e
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro h
    change G.Adj i j at h
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact del ⟨(i,j),lt,h⟩
    · rw [Sym2.eq_swap]
      exact del ⟨(j,i),gt,h.symm⟩
end Rigidity
