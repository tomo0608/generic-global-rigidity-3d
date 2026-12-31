module

public import Rigidity.Euclidean3.Stress.Crossing

@[expose] public section

open Set Filter Topology
open scoped Classical
noncomputable section
namespace Rigidity.Crossing
variable {X : Type} [TopologicalSpace X]

def jump (g : X → ZMod 2) (x : X) : ZMod 2 :=
  if ∃ v, ∀ᶠ y in 𝓝[≠] x, g y = v then 0 else 1

lemma sides {g : ℝ → ZMod 2} {x : ℝ} {l r : ZMod 2}
    (hl : ∀ᶠ y in 𝓝[<] x, g y = l) (hr : ∀ᶠ y in 𝓝[>] x, g y = r) :
    jump g x = l + r := by
  have iff : (∃ v, ∀ᶠ y in 𝓝[≠] x, g y = v) ↔ l = r := by
    rw [← nhdsLT_sup_nhdsGT]
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨a,b⟩ := eventually_sup.mp h
      obtain ⟨_,e,f⟩ := (hl.and a).exists
      obtain ⟨_,i,j⟩ := (hr.and b).exists
      exact e.symm.trans (f.trans (j.symm.trans i))
    · rintro rfl
      exact ⟨l,eventually_sup.mpr ⟨hl,hr⟩⟩
  unfold jump
  simp only [iff]
  revert hl hr
  suffices (if l = r then (0 : ZMod 2) else 1) = l + r from fun _ _ => this
  exact (by decide : ∀ a b : ZMod 2, (if a = b then (0 : ZMod 2) else 1) = a + b) l r

lemma twice (v : ZMod 2) : v + v = 0 :=
  (by decide : ∀ a : ZMod 2, a + a = 0) v

lemma interval (g : ℝ → ZMod 2) (D : Finset ℝ) (a b : ℝ) (ab : a < b)
    (inside : ∀ x ∈ D, x ∈ Ioo a b)
    (lc : ∀ x ∈ Ioo a b, x ∉ D → ∀ᶠ y in 𝓝 x, g y = g x) :
    ∃ l r, (∀ᶠ y in 𝓝[>] a, g y = l) ∧ (∀ᶠ y in 𝓝[<] b, g y = r) ∧
      ∑ x ∈ D, jump g x = l + r := by
  induction D using Finset.strongInductionOn generalizing a b with
  | _ D ih =>
    by_cases h : D.Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨ax,xb⟩ := inside x hx
      let L := D.filter (· < x)
      let R := D.filter (x < ·)
      have subL : L ⊂ D := ⟨Finset.filter_subset _ _,fun h => (lt_irrefl x)
        (Finset.mem_filter.mp (h hx)).2⟩
      have subR : R ⊂ D := ⟨Finset.filter_subset _ _,fun h => (lt_irrefl x)
        (Finset.mem_filter.mp (h hx)).2⟩
      obtain ⟨l,u,hl,hu,el⟩ := ih L subL a x ax (by
        intro t ht
        obtain ⟨d,e⟩ := Finset.mem_filter.mp ht
        exact ⟨(inside t d).1,e⟩) (fun t ht nt =>
          lc t ⟨ht.1,ht.2.trans xb⟩ (fun d => nt (Finset.mem_filter.mpr ⟨d,ht.2⟩)))
      obtain ⟨v,r,hv,hr,er⟩ := ih R subR x b xb (by
        intro t ht
        obtain ⟨d,e⟩ := Finset.mem_filter.mp ht
        exact ⟨e,(inside t d).2⟩) (fun t ht nt =>
          lc t ⟨ax.trans ht.1,ht.2⟩ (fun d => nt (Finset.mem_filter.mpr ⟨d,ht.1⟩)))
      refine ⟨l,r,hl,hr,?_⟩
      have eq : D = insert x (L ∪ R) := by
        ext t
        simp only [L,R,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
        rcases lt_trichotomy t x with e|e|e
        · simp [e,e.ne,not_lt.mpr e.le]
        · subst t; simp [hx]
        · simp [e,e.ne',not_lt.mpr e.le]
      have dis : Disjoint L R := Finset.disjoint_left.mpr fun t ht ht' =>
        (Finset.mem_filter.mp ht).2.asymm (Finset.mem_filter.mp ht').2
      rw [eq,Finset.sum_insert (by simp [L,R]),Finset.sum_union dis,el,er,sides hu hv]
      calc
        _ = (u+u)+(v+v)+(l+r) := by ac_rfl
        _ = _ := by rw [twice,twice,zero_add,zero_add]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp h
      subst D
      letI : TopologicalSpace (ZMod 2) := ⊥
      letI : DiscreteTopology (ZMod 2) := ⟨rfl⟩
      have ct : ContinuousOn g (Ioo a b) := by
        intro x hx
        exact (continuousAt_const.congr ((lc x hx (by simp)).mono fun _ e => e.symm)).continuousWithinAt
      obtain ⟨t,ht⟩ := nonempty_Ioo.mpr ab
      have c : ∀ y ∈ Ioo a b, g y = g t := fun _ hy => isPreconnected_Ioo.constant ct hy ht
      exact ⟨g t,g t,mem_of_superset (Ioo_mem_nhdsGT ab) c,
        mem_of_superset (Ioo_mem_nhdsLT ab) c,by rw [Finset.sum_empty,twice]⟩

structure Arc (X : Type) [TopologicalSpace X] where
  c : ℝ → X
  U : Set ℝ
  op : IsOpen U
  inj : InjOn c U
  ct : ∀ t ∈ U, ContinuousAt c t
  images : ∀ V ⊆ U, IsOpen V → IsOpen (c '' V)

namespace Arc
variable (A : Arc X)

lemma transfer (g : X → ZMod 2) {t : ℝ} (ht : t ∈ A.U) :
    jump (g ∘ A.c) t = jump g (A.c t) := by
  have eq : (∃ v, ∀ᶠ y in 𝓝[≠] t, g (A.c y) = v) ↔
      (∃ v, ∀ᶠ y in 𝓝[≠] A.c t, g y = v) := by
    constructor
    · rintro ⟨v,h⟩
      obtain ⟨W,w,wo,tw⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
      refine ⟨v,eventually_nhdsWithin_iff.mpr ?_⟩
      have nb := (A.images _ inter_subset_left (A.op.inter wo)).mem_nhds
        (mem_image_of_mem A.c (show t ∈ A.U ∩ W from ⟨ht,tw⟩))
      filter_upwards [nb] with y hy
      obtain ⟨s,hs,rfl⟩ := hy
      exact fun ne => w hs.2 (fun e => ne (congrArg A.c e))
    · rintro ⟨v,h⟩
      refine ⟨v,eventually_nhdsWithin_iff.mpr ?_⟩
      filter_upwards [A.op.mem_nhds ht,(A.ct t ht).eventually
        (eventually_nhdsWithin_iff.mp h)] with y hy e
      exact fun ne => e (fun he => ne (A.inj hy ht he))
  simp only [jump,Function.comp_apply,eq]

lemma pull (D : Finset X) {a b : ℝ} (sub : Ioo a b ⊆ A.U) :
    (Ioo a b ∩ A.c ⁻¹' (D : Set X)).Finite := by
  apply Set.Finite.of_finite_image _ (A.inj.mono (inter_subset_left.trans sub))
  exact D.finite_toSet.subset (image_subset_iff.mpr fun _ h => h.2)

lemma sum_zero (g : X → ZMod 2) (D : Finset X)
    (lc : ∀ x ∉ D, ∀ᶠ y in 𝓝 x, g y = g x)
    {a b : ℝ} (ab : a < b) (sub : Icc a b ⊆ A.U)
    (off : ∀ x ∉ A.c '' Ioo a b, ∀ᶠ y in 𝓝 x, g y = 0) :
    ∑ x ∈ D, jump g x = 0 := by
  have s := Ioo_subset_Icc_self.trans sub
  let E := (A.pull D s).toFinset
  have mem (t : ℝ) : t ∈ E ↔ t ∈ Ioo a b ∧ A.c t ∈ D := by
    simp [E]
  have pullLC : ∀ x ∈ Ioo a b, x ∉ E → ∀ᶠ y in 𝓝 x, (g ∘ A.c) y = (g ∘ A.c) x :=
    fun x hx h => (A.ct x (s hx)).eventually (lc _ (fun d => h ((mem x).mpr ⟨hx,d⟩)))
  obtain ⟨l,r,hl,hr,eq⟩ := interval (g ∘ A.c) E a b ab
    (fun t ht => ((mem t).mp ht).1) pullLC
  have tail0 (t : ℝ) (ht : t ∈ Icc a b) (nt : t ∉ Ioo a b) :
      ∀ᶠ y in 𝓝 t, (g ∘ A.c) y = 0 := by
    refine (A.ct t (sub ht)).eventually (off _ ?_)
    rintro ⟨u,hu,e⟩
    exact nt ((A.inj (s hu) (sub ht) e) ▸ hu)
  obtain ⟨_,el,ez⟩ := (hl.and ((tail0 a (left_mem_Icc.mpr ab.le)
    (by simp)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨_,er,ew⟩ := (hr.and ((tail0 b (right_mem_Icc.mpr ab.le)
    (by simp)).filter_mono nhdsWithin_le_nhds)).exists
  rw [el.symm.trans ez,er.symm.trans ew,zero_add] at eq
  let F := D.filter (· ∈ A.c '' Ioo a b)
  have lift : ∑ t ∈ E, jump (g ∘ A.c) t = ∑ x ∈ F, jump g x := by
    apply Finset.sum_bij (fun t _ => A.c t)
    · intro t ht
      obtain ⟨i,d⟩ := (mem t).mp ht
      exact Finset.mem_filter.mpr ⟨d,t,i,rfl⟩
    · exact fun t ht u hu => A.inj (s ((mem t).mp ht).1) (s ((mem u).mp hu).1)
    · intro x hx
      obtain ⟨d,t,i,rfl⟩ := Finset.mem_filter.mp hx
      exact ⟨t,(mem t).mpr ⟨i,d⟩,rfl⟩
    · exact fun t ht => A.transfer g (s ((mem t).mp ht).1)
  rw [← Finset.sum_subset (show F ⊆ D from Finset.filter_subset _ _) (by
    intro x xd xf
    have o := off x (fun h => xf (Finset.mem_filter.mpr ⟨xd,h⟩))
    exact if_pos ⟨0,o.filter_mono nhdsWithin_le_nhds⟩ : ∀ x ∈ D, x ∉ F → jump g x = 0)]
  exact lift.symm.trans eq

end Arc

def Regular (D : Finset X) (g : X → ZMod 2) :=
  ∀ x ∉ D, ∀ᶠ y in 𝓝 x, g y = g x

lemma Arc.limits (A : Arc X) (h : 0 ∈ A.U) {D : Finset X} {g : X → ZMod 2}
    (lc : Regular D g) :
    ∃ l r, (∀ᶠ y in 𝓝[<] (0:ℝ), (g ∘ A.c) y = l) ∧
      (∀ᶠ y in 𝓝[>] (0:ℝ), (g ∘ A.c) y = r) := by
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (A.op.mem_nhds h)
  have get (u v : ℝ) (uv : u < v) (s : Ioo u v ⊆ A.U) :
      ∃ l r, (∀ᶠ y in 𝓝[>] u, (g ∘ A.c) y = l) ∧
        (∀ᶠ y in 𝓝[<] v, (g ∘ A.c) y = r) := by
    obtain ⟨l,r,hl,hr,_⟩ := interval (g ∘ A.c) (A.pull D s).toFinset u v uv
      (fun t ht => ((A.pull D s).mem_toFinset.mp ht).1)
      (fun t ht nt => (A.ct t (s ht)).eventually (lc _ (fun d =>
        nt ((A.pull D s).mem_toFinset.mpr ⟨ht,d⟩))))
    exact ⟨l,r,hl,hr⟩
  obtain ⟨_,l,_,hl⟩ := get a 0 ha (fun _ ht => sub ⟨ht.1,ht.2.trans hb⟩)
  obtain ⟨r,_,hr,_⟩ := get 0 b hb (fun _ ht => sub ⟨ha.trans ht.1,ht.2⟩)
  exact ⟨l,r,hl,hr⟩

lemma jump_add {D : Finset X} {g k : X → ZMod 2} (hg : Regular D g)
    (hk : Regular D k) (x : X) (chart : LineChart x) :
    jump (g+k) x = jump g x + jump k x := by
  obtain ⟨c,U,rfl,op,h,inj,ct,o⟩ := chart
  let A : Arc X := ⟨c,U,op,inj,ct,o⟩
  obtain ⟨l,r,hl,hr⟩ := A.limits h hg
  obtain ⟨u,v,hu,hv⟩ := A.limits h hk
  change jump (g+k) (A.c 0) = jump g (A.c 0) + jump k (A.c 0)
  rw [← A.transfer _ h,← A.transfer _ h,← A.transfer _ h,sides hl hr,sides hu hv,
    sides (g := (g+k) ∘ A.c) (l := l+u) (r := r+v)
      ((hl.and hu).mono fun _ e => congrArg₂ (· + ·) e.1 e.2)
      ((hr.and hv).mono fun _ e => congrArg₂ (· + ·) e.1 e.2)]
  ac_rfl
end Rigidity.Crossing
