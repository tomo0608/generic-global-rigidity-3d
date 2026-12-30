import Rigidity.LineChart
open Set Function Topology Filter Module
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2} {o : Fin n}

def Anchored (p : ℝ) (b : Point 2) :=
  {T : Point 2 ≃ Point 2 // (∀ a c, measureP p (T a) (T c) = measureP p a c) ∧ T b = b}

theorem finite_anchored (hp : 1 < p) (hne : p ≠ 2) (b : Point 2) :
    Finite (Anchored p b) := by
  let F : (Fin 2 → Fin 2 → Option Bool) → Point 2 → Point 2 :=
    fun c a k => b k + ∑ i, (a i - b i) * signVal (c i k)
  let f : Anchored p b → Point 2 → Point 2 := fun T => T.val
  have inj : Injective f := by
    intro T S h
    exact Subtype.ext (Equiv.ext (congrFun h))
  have sub : range f ⊆ range F := by
    rintro _ ⟨⟨T,hT,hb⟩,rfl⟩
    obtain ⟨L,hL⟩ := linear_part hp T hT
    have iso (a) : measureP p (L a) 0 = measureP p a 0 := by
      rw [hL]
      simpa [measureP] using hT a 0
    choose c hc using signs hp hne L iso
    refine ⟨c,?_⟩
    funext a k
    have basis : ∑ i, (a-b) i • unitDir 2 i = a-b := by
      ext l
      simp [Finset.sum_apply,unitDir,Pi.single_apply,mul_ite]
    have e := congrArg (fun z => L z k) basis
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at e
    change b k + ∑ i, (a i - b i) * signVal (c i k) = T a k
    simp only [hc]
    rw [e,map_sub,hL,hL,hb]
    simp only [Pi.sub_apply]
    ring
  letI := ((finite_range F).subset sub).to_subtype
  exact Finite.of_injective (rangeFactorization f) (fun _ _ h => inj (congrArg Subtype.val h))

def orbitRel (G : Graph n) (p : ℝ) (x : Config n 2) (o : Fin n) :
    Setoid (pinnedFiber G p x o) where
  r a b := Congruent p a.val b.val
  iseqv := by
    constructor
    · exact fun a => ⟨Equiv.refl _,fun _ _ => rfl,fun _ => rfl⟩
    · rintro a b ⟨T,hT,h⟩
      refine ⟨T.symm,fun u v => ?_,fun i => ?_⟩
      · simpa using (hT (T.symm u) (T.symm v)).symm
      · exact T.symm_apply_eq.mpr (h i).symm
    · rintro a b c ⟨T,hT,h⟩ ⟨S,hS,g⟩
      exact ⟨T.trans S,fun u v => (hS _ _).trans (hT u v),fun i =>
        (congrArg S (h i)).trans (g i)⟩

lemma pin_eq (y : pinnedFiber G p x o) : y.val o = x o :=
  congrArg Prod.snd (show pinned G p o y.val = pinned G p o x from y.property)

def act (T : Anchored p (x o)) (y : pinnedFiber G p x o) : pinnedFiber G p x o := by
  refine ⟨fun i => T.val (y.val i),?_⟩
  have h : pinned G p o y.val = pinned G p o x := y.property
  refine Eq.trans (b := pinned G p o y.val) (Prod.ext ?_ ?_) h
  · exact funext fun e => T.property.1 (y.val (src e)) (y.val (dst e))
  · change T.val (y.val o) = y.val o
    rw [pin_eq,T.property.2]

theorem act_cont (hp : 1 < p) (T : Anchored p (x o)) :
    Continuous (act (G := G) (x := x) (o := o) T) := by
  obtain ⟨L,h⟩ := linear_part hp T.val T.property.1
  have eq : (⇑T.val) = fun z => L z + T.val 0 :=
    funext fun z => sub_eq_iff_eq_add.mp (h z).symm
  have ct : Continuous T.val := by rw [eq]; exact L.continuous_of_finiteDimensional.add continuous_const
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact continuous_pi fun i => ct.comp ((continuous_apply i).comp continuous_subtype_val)

lemma basis_chart (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (ind : IndependentAt G p x) (size : ec G = 2*n-3)
    (conn : G.Connected) (o : Fin n) (a : pinnedFiber G p x o) : LineChart a := by
  obtain ⟨_,sur,dim,_⟩ := (compact_regular_fiber hn hp hne hx ind size conn o).2 a.val a.property
  have hd : HasStrictFDerivAt (pinned G p o) (fderiv ℝ (pinned G p o) a.val) a.val := by
    rw [(pinned_deriv hp o).fderiv]
    exact (all_strict hp).prodMk (ContinuousLinearMap.proj o :
      Config n 2 →L[ℝ] Point 2).hasStrictFDerivAt
  exact implicit_line (x := a) (b := pinned G p o x) hd sur dim

theorem quotient_chart (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (ind : IndependentAt G p x) (size : ec G = 2*n-3)
    (conn : G.Connected) (o : Fin n) :
    CompactSpace (Quotient (orbitRel G p x o)) ∧ T2Space (Quotient (orbitRel G p x o)) ∧
    IsOpenMap (Quotient.mk (orbitRel G p x o)) ∧
    ∀ y : Quotient (orbitRel G p x o), LineChart y := by
  obtain ⟨compact,reg⟩ := compact_regular_fiber hn hp hne hx ind size conn o
  letI : CompactSpace (pinnedFiber G p x o) := isCompact_iff_compactSpace.mp compact
  letI := finite_anchored hp hne (x o)
  let q := Quotient.mk (orbitRel G p x o)
  have rel (a b : pinnedFiber G p x o) : q a = q b ↔
      ∃ T : Anchored p (x o), act T a = b := by
    rw [show q = Quotient.mk (orbitRel G p x o) from rfl,Quotient.eq]
    constructor
    · rintro ⟨T,hT,h⟩
      have fix : T (x o) = x o := by
        exact (congrArg T (pin_eq a).symm).trans ((h o).trans (pin_eq b))
      exact ⟨⟨T,hT,fix⟩,Subtype.ext (funext h)⟩
    · rintro ⟨T,rfl⟩
      exact ⟨T.val,T.property.1,fun _ => rfl⟩
  have free (T : Anchored p (x o)) (a : pinnedFiber G p x o) (h : act T a = a) :
      ∀ b : pinnedFiber G p x o, act T b = b := by
    have idT := (reg a.val a.property).2.2.2 T.val T.property.1
      (fun i => congrFun (congrArg Subtype.val h) i)
    exact fun b => Subtype.ext (funext fun i => idT (b.val i))
  have chart := basis_chart hn hp hne hx ind size conn o
  obtain ⟨op,t2,line⟩ := finite_orbit_chart q isQuotientMap_quotient_mk'
    (act (G := G) (x := x) (o := o)) (act_cont hp) rel free chart
  exact ⟨inferInstance,t2,op,line⟩
end Rigidity.Plane
