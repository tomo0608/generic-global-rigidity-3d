module

public import Rigidity.Euclidean3.Stress.FiberDerivative
public import Rigidity.Euclidean3.Stress.OrbitCompact

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


lemma cross (s : Stress G V p M) (e : S)
    (sur : Function.Surjective (projected S M o (pinAt V o p))) (U : Set (Config n 3))
    (hu : U ∈ 𝓝 (pinAt V o p)) :
    ∃ a ∈ fiber (S.erase e.val) M o p ∩ U, ∃ b ∈ fiber (S.erase e.val) M o p ∩ U,
      measure S a e < measure S (pinAt V o p) e ∧
      measure S (pinAt V o p) e < measure S b e := by
  let x : pinnedSpace M V o := ⟨_,pin_mem s o s.coordinate⟩
  let f := fun y : pinnedSpace M V o => measure S y.val
  have openMap : Filter.map f (𝓝 x) = 𝓝 (f x) :=
    (strict S x).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (df_surj sur))
  have m : f '' (Subtype.val ⁻¹' U) ∈ 𝓝 (f x) := by
    rw [← openMap]
    exact image_mem_map (continuous_subtype_val.continuousAt.preimage_mem_nhds hu)
  let path : ℝ → (S → ℝ) := fun t i => f x i + if i.val = e.val then t else 0
  have cp : Continuous path := by
    apply continuous_pi
    intro i
    by_cases h : i.val = e.val <;> simp only [path, h, if_true, if_false] <;> fun_prop
  have z : path 0 = f x := funext fun i => by simp [path]
  have nb : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y ∈ fiber (S.erase e.val) M o p ∩ U,
      measure S y e = measure S (pinAt V o p) e + t := by
    rw [← z] at m
    filter_upwards [cp.continuousAt.preimage_mem_nhds m] with t ht
    obtain ⟨y,hy,eq⟩ := ht
    refine ⟨y.val,⟨⟨y.property,?_⟩,hy⟩,?_⟩
    · funext i
      obtain ⟨ne,is⟩ := mem_erase.mp i.property
      have r := congrFun eq ⟨i.val,is⟩
      simp only [path,if_neg ne,add_zero] at r
      exact r.trans (congrFun (congrArg (pick S) (pin_lengths G V o p)) ⟨i.val,is⟩)
    simpa [path] using congrFun eq e
  obtain ⟨t,ht,a,ma,ea⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Iio 0).and (nb.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u,hu,b,mb,eb⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioi 0).and (nb.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,ma,b,mb,ea.trans_lt (add_lt_of_neg_right _ ht),eb.symm ▸ lt_add_of_pos_right _ hu⟩

end Rigidity.E3.GHT
