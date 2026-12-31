module

public import Rigidity.FiberConstant
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Function Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Rigidity
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def LineChart (x : X) :=
  ∃ (c : ℝ → X) (U : Set ℝ), c 0 = x ∧ IsOpen U ∧ 0 ∈ U ∧ InjOn c U ∧
    (∀ t ∈ U, ContinuousAt c t) ∧ ∀ V ⊆ U, IsOpen V → IsOpen (c '' V)

lemma LineChart.map {x : X} (h : LineChart x) {q : X → Y} (cq : Continuous q)
    (oq : IsOpenMap q) {S : Set X} (hs : S ∈ 𝓝 x) (inj : InjOn q S) : LineChart (q x) := by
  obtain ⟨c,U,rfl,op,m,i,ct,o⟩ := h
  obtain ⟨V,sub,vo,vm⟩ := mem_nhds_iff.mp ((ct 0 m).preimage_mem_nhds hs)
  refine ⟨q ∘ c,U ∩ V,rfl,op.inter vo,⟨m,vm⟩,?_,?_,?_⟩
  · exact fun _ a _ b e => i a.1 b.1 (inj (sub a.2) (sub b.2) e)
  · exact fun t ht => cq.continuousAt.comp (ct t ht.1)
  · intro W hw ow
    rw [image_comp]
    exact oq _ (o W (hw.trans inter_subset_left) ow)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma implicit_line {f : E → F} {b : F} {x : {a | f a = b}} {D : E →L[ℝ] F}
    (hd : HasStrictFDerivAt f D x.val) (sur : Surjective D)
    (one : finrank ℝ (LinearMap.ker D.toLinearMap) = 1) : LineChart x := by
  letI := FiniteDimensional.complete ℝ E
  let K := LinearMap.ker D.toLinearMap
  let B : ℝ ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq ((finrank_self ℝ).trans one.symm)
  have top := LinearMap.range_eq_top.mpr (show Surjective D.toLinearMap from sur)
  let A := hd.implicitToOpenPartialHomeomorph f D top
  let l := fun t : ℝ => (b,B t)
  have cl : Continuous l := continuous_const.prodMk B.continuous
  let U := l ⁻¹' A.target
  have op : IsOpen U := A.open_target.preimage cl
  have ax : A x.val = l 0 := by
    unfold A l
    rw [hd.implicitToOpenPartialHomeomorph_self top,x.property,map_zero]
  have mx : x.val ∈ A.source := hd.mem_implicitToOpenPartialHomeomorph_source top
  have m : 0 ∈ U := show l 0 ∈ A.target by rw [← ax]; exact A.map_source mx
  have ok (t) (ht : t ∈ U) : f (A.symm (l t)) = b :=
    (hd.implicitToOpenPartialHomeomorph_fst top _).symm.trans (congrArg Prod.fst (A.right_inv ht))
  let c := fun t => if ht : t ∈ U then (⟨A.symm (l t),ok t ht⟩ : {a | f a = b}) else x
  have val (t) (ht : t ∈ U) : (c t).val = A.symm (l t) := by simp [c,ht]
  have ac (t) (ht : t ∈ U) : A (c t).val = l t := by rw [val t ht,A.right_inv ht]
  refine ⟨c,U,Subtype.ext ?_,op,m,?_,?_,?_⟩
  · rw [val 0 m,← ax,A.left_inv mx]
  · intro s hs t ht eq
    apply B.injective
    exact congrArg Prod.snd ((ac s hs).symm.trans (by rw [eq,ac t ht]))
  · intro t ht
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply ((A.continuousAt_symm ht).comp cl.continuousAt).congr
    filter_upwards [op.mem_nhds ht] with s hs using (val s hs).symm
  · intro V vu vo
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨t,ht,rfl⟩
    have src : (c t).val ∈ A.source := by rw [val t (vu ht)]; exact A.map_target (vu ht)
    let d := fun y : {a | f a = b} => B.symm (A y.val).2
    have dc : ContinuousAt d (c t) := B.symm.continuousAt.comp
      ((A.continuousAt src).comp continuous_subtype_val.continuousAt).snd
    have dt : d (c t) = t := by simp [d,ac t (vu ht),l]
    filter_upwards [dc.preimage_mem_nhds (vo.mem_nhds (show d (c t) ∈ V by rwa [dt])),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (A.open_source.mem_nhds src)]
      with y hy sy
    refine ⟨d y,hy,Subtype.ext ?_⟩
    have ld : l (d y) = A y.val := Prod.ext (y.property.symm.trans (hd.implicitToOpenPartialHomeomorph_fst top _).symm) (B.apply_symm_apply _)
    rw [val _ (vu hy),ld,A.left_inv sy]
end Rigidity
