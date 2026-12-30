import Rigidity.Jump
open Set Filter Topology
open scoped Classical
noncomputable section
namespace Rigidity.Crossing
variable {X : Type} [TopologicalSpace X] [T2Space X]

structure Patch (X : Type) [TopologicalSpace X] where
  A : Arc X
  a : ℝ
  b : ℝ
  ab : a < b
  sub : Icc a b ⊆ A.U
  u : ℝ
  v : ℝ
  au : a < u
  vb : v < b

namespace Patch
variable (P : Patch X)
def region := P.A.c '' Ioo P.u P.v
def ends : Finset X := {P.A.c P.u,P.A.c P.v}

omit [T2Space X] in
lemma inner : Icc P.u P.v ⊆ Ioo P.a P.b :=
  fun _ h => ⟨P.au.trans_le h.1,h.2.trans_lt P.vb⟩

omit [T2Space X] in
lemma opened : IsOpen P.region :=
  P.A.images _ (Ioo_subset_Icc_self.trans
    (P.inner.trans (Ioo_subset_Icc_self.trans P.sub))) isOpen_Ioo

lemma outside {x : X} (h : x ∉ P.A.c '' Icc P.u P.v) :
    ∀ᶠ y in 𝓝 x, y ∉ P.region := by
  have closed := (isCompact_Icc.image_of_continuousOn
    (show ContinuousOn P.A.c (Icc P.u P.v) from fun t ht =>
      (P.A.ct t (P.sub (Ioo_subset_Icc_self (P.inner ht)))).continuousWithinAt)).isClosed
  exact (closed.isOpen_compl.eventually_mem h).mono fun _ hy e =>
    hy (image_mono Ioo_subset_Icc_self e)

lemma stable {x : X} (h : x ∉ P.ends) :
    ∀ᶠ y in 𝓝 x, y ∈ P.region ↔ x ∈ P.region := by
  by_cases m : x ∈ P.region
  · exact (P.opened.eventually_mem m).mono fun _ e => iff_of_true e m
  have n : x ∉ P.A.c '' Icc P.u P.v := by
    rintro ⟨t,⟨l,r⟩,rfl⟩
    rcases l.eq_or_lt with e|e
    · subst t; exact h (by simp [ends])
    rcases r.eq_or_lt with f|f
    · subst t; exact h (by simp [ends])
    exact m ⟨t,⟨e,f⟩,rfl⟩
  exact (P.outside n).mono fun _ e => iff_of_false e m

omit [T2Space X] in
lemma exists_mem {x : X} (chart : LineChart x) : ∃ P : Patch X, x ∈ P.region := by
  obtain ⟨c,U,rfl,op,h,inj,ct,o⟩ := chart
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds h)
  obtain ⟨l,al,hl⟩ := exists_between ha
  obtain ⟨r,hr,rb⟩ := exists_between hb
  obtain ⟨u,lu,hu⟩ := exists_between hl
  obtain ⟨v,hv,vr⟩ := exists_between hr
  exact ⟨⟨⟨c,U,op,inj,ct,o⟩,l,r,hl.trans hr,
    fun _ t => sub ⟨al.trans_le t.1,t.2.trans_lt rb⟩,u,v,lu,vr⟩,0,⟨hu,hv⟩,rfl⟩
end Patch

lemma parity (chart : ∀ x : X, LineChart x) (T : Finset (Patch X)) (D : Finset X)
    (ends : ∀ P ∈ T, P.ends ⊆ D) (g : X → ZMod 2) (lc : Regular D g)
    (cover : ∀ x, g x ≠ 0 → ∃ P ∈ T, x ∈ P.region) :
    ∑ x ∈ D, jump g x = 0 := by
  induction T using Finset.induction_on generalizing g with
  | empty =>
    apply Finset.sum_eq_zero
    intro x _
    exact if_pos ⟨0,Eventually.of_forall fun y => by
      by_contra h
      obtain ⟨_,m,_⟩ := cover y h
      simp at m⟩
  | @insert P T _ ih =>
    let f := P.region.indicator g
    let k := P.regionᶜ.indicator g
    have stable (x : X) (hx : x ∉ D) :=
      P.stable (x := x) (fun e => hx (ends P (Finset.mem_insert_self _ _) e))
    have lf : Regular D f := by
      intro x hx
      filter_upwards [stable x hx,lc x hx] with y m e
      simp only [f,indicator,m,e]
    have lk : Regular D k := by
      intro x hx
      filter_upwards [stable x hx,lc x hx] with y m e
      simp only [k,indicator,mem_compl_iff,m,e]
    have sf := P.A.sum_zero f D lf P.ab P.sub (by
      intro x hx
      exact (P.outside (fun e => hx (image_mono P.inner e))).mono fun _ h =>
        indicator_of_not_mem h _)
    have sk := ih (fun Q h => ends Q (Finset.mem_insert_of_mem h)) k lk (by
      intro x hx
      have m : x ∉ P.region := fun e => hx (indicator_of_not_mem (not_not.mpr e) _)
      obtain ⟨Q,hq,r⟩ := cover x (by simpa [k,m] using hx)
      rcases Finset.mem_insert.mp hq with rfl|q
      · exact (m r).elim
      exact ⟨Q,q,r⟩)
    have eq : g = f+k := by
      ext x
      by_cases m : x ∈ P.region <;> simp [f,k,m]
    rw [eq]
    simp_rw [fun x => jump_add lf lk x (chart x)]
    rw [Finset.sum_add_distrib,sf,sk,zero_add]

lemma removable (chart : ∀ x : X, LineChart x) {S : Set X} (hs : IsCompact S)
    (g : X → ZMod 2) (z : X) (lc : ∀ x ≠ z, ∀ᶠ y in 𝓝 x, g y = g x)
    (supp : ∀ x, g x ≠ 0 → x ∈ S) :
    ∃ v, ∀ᶠ y in 𝓝[≠] z, g y = v := by
  obtain ⟨T,ht⟩ := hs.elim_finite_subcover Patch.region Patch.opened
    (fun x _ => mem_iUnion.mpr (Patch.exists_mem (chart x)))
  let D := insert z (T.biUnion Patch.ends)
  have zd : z ∈ D := Finset.mem_insert_self _ _
  have h := parity chart T D
    (fun P hp _ e => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P,hp,e⟩))
    g (fun x hx => lc x (fun e => hx (e.symm ▸ zd))) (by
      intro x hx
      obtain ⟨P,m⟩ := mem_iUnion.mp (ht (supp x hx))
      obtain ⟨pt,px⟩ := mem_iUnion.mp m
      exact ⟨P,pt,px⟩)
  rw [Finset.sum_eq_single_of_mem z zd (fun x _ ne =>
    show jump g x = 0 from if_pos ⟨g x,(lc x ne).filter_mono nhdsWithin_le_nhds⟩)] at h
  apply Classical.byContradiction
  intro bad
  simp [jump,bad] at h

theorem crossing : NoSingleCrossing := by
  intro X _ _ S hs os conn chart f cf a ha b hb z hz az zb
  by_contra! unique
  let g : X → ZMod 2 := fun x => if x ∈ S ∧ f x < f z then 1 else 0
  have lc : ∀ x ≠ z, ∀ᶠ y in 𝓝 x, g y = g x := by
    intro x ne
    by_cases m : x ∈ S
    · rcases lt_or_gt_of_ne (show f x ≠ f z from fun e => ne (unique x m e)) with l|r
      · filter_upwards [os.mem_nhds m,cf.continuousAt.eventually (gt_mem_nhds l)] with y ym yl
        simp [g,ym,m,l,show f y < f z from yl]
      · filter_upwards [cf.continuousAt.eventually (lt_mem_nhds r)] with y yr
        simp [g,r.asymm,(show f z < f y from yr).asymm]
    · filter_upwards [hs.isClosed.isOpen_compl.mem_nhds m] with y ym
      simp [g,m,show y ∉ S from ym]
  obtain ⟨v,hv⟩ := removable chart hs g z lc (by
    intro x hx
    apply Classical.byContradiction
    intro n
    simp [g,n] at hx)
  obtain ⟨W,w,wo,zw⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hv)
  have cl := ((hs.diff wo).image cf).isClosed
  have out : f z ∉ f '' (S \ W) := by
    rintro ⟨y,⟨ys,yw⟩,e⟩
    exact yw ((unique y ys e).symm ▸ zw)
  have nb := cl.isOpen_compl.mem_nhds out
  obtain ⟨l,⟨al,lz⟩,lo⟩ := (Eventually.and
    (show ∀ᶠ t in 𝓝[<] (f z), t ∈ Ioo (f a) (f z) from Ioo_mem_nhdsLT az)
    (mem_nhdsWithin_of_mem_nhds nb : ∀ᶠ t in 𝓝[<] (f z), t ∉ f '' (S \ W))).exists
  obtain ⟨r,⟨zr,rb⟩,ro⟩ := (Eventually.and
    (show ∀ᶠ t in 𝓝[>] (f z), t ∈ Ioo (f z) (f b) from Ioo_mem_nhdsGT zb)
    (mem_nhdsWithin_of_mem_nhds nb : ∀ᶠ t in 𝓝[>] (f z), t ∉ f '' (S \ W))).exists
  obtain ⟨x,xs,rfl⟩ := conn.intermediate_value ha hz cf.continuousOn ⟨al.le,lz.le⟩
  obtain ⟨y,ys,rfl⟩ := conn.intermediate_value hz hb cf.continuousOn ⟨zr.le,rb.le⟩
  have xw : x ∈ W := by_contra fun n => lo ⟨x,⟨xs,n⟩,rfl⟩
  have yw : y ∈ W := by_contra fun n => ro ⟨y,⟨ys,n⟩,rfl⟩
  have e : g x = g y := (w xw (fun h => lz.ne (congrArg f h))).trans
    (w yw (fun h => zr.ne' (congrArg f h))).symm
  simp [g,xs,lz,zr.asymm] at e
end Rigidity.Crossing

theorem Rigidity.Plane.necessary {n : ℕ} {G : Rigidity.Graph n} {p : ℝ}
    {x : Rigidity.Config n 2} (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : Rigidity.PGeneric p x) (hg : Rigidity.Global G p x) :
    Rigidity.TwoConnected G ∧ Rigidity.Redundant G 2 :=
  Rigidity.Plane.necessary_of_crossing Rigidity.Crossing.crossing hn hp hne hx hg

namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

theorem iff_irrational (hn : 3 ≤ n) (hp : 1 < p) (irr : Irrational p)
    (hx : PGeneric p x) : Global G p x ↔ TwoConnected G ∧ Redundant G 2 :=
  ⟨necessary hn hp (by simpa using irr.ne_int 2) hx,
    fun h => global_irrational hp irr hx h.1 h.2⟩

theorem iff_large_den (hn : 3 ≤ n) (q : ℚ) (hp : 1 < (q : ℝ)) (hne : (q : ℝ) ≠ 2)
    (den : n - 2 < q.den) (hx : PGeneric (q : ℝ) x) :
    Global G (q : ℝ) x ↔ TwoConnected G ∧ Redundant G 2 :=
  ⟨necessary hn hp hne hx,fun h => global_large_den q hp hne den hx h.1 h.2⟩

theorem iff_cofinite (hn : 3 ≤ n) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ p ∈ E, ∃ q : ℚ, (q : ℝ) = p ∧ q.den ≤ n - 2) ∧
      ∀ p : ℝ, 1 < p → p ≠ 2 → p ∉ E → ∀ (G : Graph n) (x : Config n 2),
        PGeneric p x → (Global G p x ↔ TwoConnected G ∧ Redundant G 2) := by
  obtain ⟨E,fin,bound,h⟩ := global_cofinite_bounded n
  exact ⟨E,fin,bound,fun p hp ne out G x hx =>
    ⟨necessary hn hp ne hx,fun r => h p hp ne out G x hx r.1 r.2⟩⟩
end Rigidity.Plane
