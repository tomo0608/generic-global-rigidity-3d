import Rigidity.PlaneQuotient
open Set Filter Function Topology SimpleGraph
open scoped Classical
noncomputable section
namespace Rigidity

lemma chart_component_open {X : Type} [TopologicalSpace X] (chart : ∀ x : X, LineChart x)
    (x : X) : IsOpen (connectedComponent x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  rw [connectedComponent_eq hy]
  obtain ⟨c,U,cy,op,h0,_,ct,o⟩ := chart y
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds h0)
  have mem : y ∈ c '' Metric.ball 0 r := ⟨0,Metric.mem_ball_self hr,cy⟩
  have conn := (convex_ball (0:ℝ) r).isPreconnected.image c
    (fun t ht => (ct t (sub ht)).continuousWithinAt)
  exact mem_of_superset ((o _ sub Metric.isOpen_ball).mem_nhds mem)
    (conn.subset_connectedComponent mem)

def NoSingleCrossing : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (S : Set X), IsCompact S → IsOpen S →
    IsPreconnected S → (∀ x : X, LineChart x) → ∀ f : X → ℝ, Continuous f →
    ∀ a ∈ S, ∀ b ∈ S, ∀ z ∈ S, f a < f z → f z < f b →
    ∃ y ∈ S, f y = f z ∧ y ≠ z

namespace Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

theorem necessary_of_crossing (cross : NoSingleCrossing)
    (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (hg : Global G p x) : TwoConnected G ∧ Redundant G 2 := by
  apply redundancy_of_bypass hn hp hne hx hg
  intro e bad
  exfalso
  obtain ⟨A,le,conn,size,ind,_⟩ := deletion_basis hn hp hne hx hg e bad
  let o : Fin n := ⟨0,by omega⟩
  let X := pinnedFiber A p x o
  let a : X := ⟨x,rfl⟩
  let C := connectedComponent a
  have oc : IsOpen C := chart_component_open (basis_chart hn hp hne hx ind size conn o) a
  letI : CompactSpace X := isCompact_iff_compactSpace.mp
    (compact_regular_fiber hn hp hne hx ind size conn o).1
  have cc : IsCompact C := isClosed_connectedComponent.isCompact
  let R := orbitRel A p x o
  let q := Quotient.mk R
  have cq : Continuous q := continuous_quotient_mk'
  obtain ⟨_,t2,oq,line⟩ := quotient_chart hn hp hne hx ind size conn o
  letI : T2Space (Quotient R) := t2
  let f : Quotient R → ℝ := Quotient.lift (fun z : X => measurements G p z.val e)
    (fun _ _ h => (Congruent.pair h (src e) (dst e)).symm)
  have cf : Continuous f := by
    apply (show IsQuotientMap q from isQuotientMap_quotient_mk').continuous_iff.mpr
    have c : Continuous (measurements G p (d := 2)) :=
      continuous_iff_continuousAt.mpr fun _ => (all_strict hp).continuousAt
    exact (continuous_apply e).comp (c.comp continuous_subtype_val)
  have ca : a ∈ C := mem_connectedComponent
  have mem := oc.mem_nhds ca
  rw [IsInducing.subtypeVal.nhds_eq_comap] at mem
  obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp mem
  obtain ⟨l,⟨lu,hl,pl,_⟩,r,⟨ru,hr,pr,_⟩,lo,hi⟩ :=
    deleted_edge_sides hn hp hne hx hg e bad o U hu
  have lift (y : Config n 2) (h : Equivalent (G.deleteEdges {s(src e,dst e)}) p x y)
      (pin : y o = x o) : y ∈ X :=
    Prod.ext (funext fun i => (h _ _ (le i.property.2)).symm) pin
  let L : X := ⟨l,lift l hl pl⟩
  let B : X := ⟨r,lift r hr pr⟩
  have cC : IsPreconnected C := isPreconnected_connectedComponent
  obtain ⟨_,⟨y,hy,rfl⟩,eq,ne⟩ := cross (Quotient R) (q '' C) (cc.image cq) (oq C oc)
    (cC.image q cq.continuousOn) line f cf (q L) ⟨L,sub lu,rfl⟩ (q B) ⟨B,sub ru,rfl⟩
    (q a) ⟨a,ca,rfl⟩ lo hi
  have all := deletion_component hn hp hne hx e bad le ind size o
    (S := Subtype.val '' C) (by rintro _ ⟨z,_,rfl⟩; exact z.property)
    (cC.image Subtype.val continuous_subtype_val.continuousOn) ⟨a,ca,rfl⟩
  have m : pinned (G.deleteEdges {s(src e,dst e)}) p o y.val =
      pinned (G.deleteEdges {s(src e,dst e)}) p o x := all ⟨y,hy,rfl⟩
  exact ne (Quotient.sound (s := R) (a := a) (b := y)
    (hg _ (restore_edge e (equivalent_of_measurements (congrArg Prod.fst m)) eq))).symm
end Plane
end Rigidity
