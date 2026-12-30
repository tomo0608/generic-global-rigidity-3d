import Rigidity.PlaneCritical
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
  let A := hd.implicitToPartialHomeomorph f D top
  let l := fun t : ℝ => (b,B t)
  have cl : Continuous l := continuous_const.prodMk B.continuous
  let U := l ⁻¹' A.target
  have op : IsOpen U := A.open_target.preimage cl
  have ax : A x.val = l 0 := by
    unfold A l
    rw [hd.implicitToPartialHomeomorph_self top,x.property,map_zero]
  have mx : x.val ∈ A.source := hd.mem_implicitToPartialHomeomorph_source top
  have m : 0 ∈ U := show l 0 ∈ A.target by rw [← ax]; exact A.map_source mx
  have ok (t) (ht : t ∈ U) : f (A.symm (l t)) = b :=
    congrArg Prod.fst (A.right_inv ht)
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
    have ld : l (d y) = A y.val := Prod.ext y.property.symm (B.apply_symm_apply _)
    rw [val _ (vu hy),ld,A.left_inv sy]

theorem finite_orbit_chart [T2Space X] {ι : Type} [Finite ι]
    (q : X → Y) (hq : IsQuotientMap q) (a : ι → X → X)
    (ct : ∀ i, Continuous (a i)) (rel : ∀ x y, q x = q y ↔ ∃ i, a i x = y)
    (free : ∀ i x, a i x = x → ∀ z, a i z = z)
    (chart : ∀ x : X, LineChart x) :
    IsOpenMap q ∧ T2Space Y ∧ ∀ y : Y, LineChart y := by
  have op : IsOpenMap q := by
    intro U ho
    rw [← hq.isOpen_preimage]
    have eq : q ⁻¹' (q '' U) = ⋃ i, a i ⁻¹' U := by
      ext x
      simp only [mem_preimage,mem_image,mem_iUnion]
      constructor
      · rintro ⟨z,hz,eq⟩
        obtain ⟨i,rfl⟩ := (rel x z).mp eq.symm
        exact ⟨i,hz⟩
      · rintro ⟨i,hi⟩
        exact ⟨_,hi,((rel x _).mpr ⟨i,rfl⟩).symm⟩
    rw [eq]
    exact isOpen_iUnion fun i => ho.preimage (ct i)
  have sep (x y : X) : ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      ∀ u ∈ U, ∀ v ∈ V, q u = q v → q x = q y ∧ (x = y → u = v) := by
    have h : ∀ᶠ z in 𝓝 (x,y), ∀ i, a i z.1 = z.2 → a i x = y := by
      apply eventually_all.mpr
      intro i
      by_cases e : a i x = y
      · exact Eventually.of_forall fun _ _ => e
      have o := isOpen_ne_fun ((ct i).comp (continuous_fst (Y := X))) continuous_snd
      exact (o.eventually_mem e).mono fun _ hn eq => (hn eq).elim
    rw [nhds_prod_eq] at h
    obtain ⟨U,hu,V,hv,sub⟩ := mem_prod_iff.mp h
    refine ⟨U,hu,V,hv,?_⟩
    intro u su v sv e
    obtain ⟨i,hi⟩ := (rel u v).mp e
    have z : a i x = y := sub (show (u,v) ∈ U ×ˢ V from ⟨su,sv⟩) i hi
    refine ⟨(rel x y).mpr ⟨i,z⟩,fun xy => (free i x (z.trans xy.symm) u).symm.trans hi⟩
  refine ⟨op,?_,?_⟩
  · apply T2Space.mk
    intro b c ne
    obtain ⟨x,rfl⟩ := hq.surjective b
    obtain ⟨y,rfl⟩ := hq.surjective c
    obtain ⟨U,hu,V,hv,s⟩ := sep x y
    refine ⟨_,_,op (interior U) isOpen_interior,op (interior V) isOpen_interior,
      ⟨x,mem_interior_iff_mem_nhds.mpr hu,rfl⟩,⟨y,mem_interior_iff_mem_nhds.mpr hv,rfl⟩,?_⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,su,rfl⟩ ⟨v,sv,hv⟩
    exact ne (s u (interior_subset su) v (interior_subset sv) hv.symm).1
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    obtain ⟨U,hu,V,hv,s⟩ := sep x x
    apply (chart x).map hq.continuous op (inter_mem hu hv)
    exact fun u su v sv e => (s u su.1 v sv.2 e).2 rfl
end Rigidity
