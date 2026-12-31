module

public import Rigidity.Euclidean3.Stress.LineChart

@[expose] public section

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

end Rigidity
