module

public import Rigidity.Forests
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section

open Set Filter Topology Function
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n}

def ray (x v : Config n d) (t : ℝ) : Config n d := fun a k => x a k + t * v a k

@[simp] theorem ray_zero (x v : Config n d) : ray x v 0 = x := by
  funext a k
  simp [ray]

theorem ray_cont (x v : Config n d) : Continuous (ray x v) := by
  unfold ray
  fun_prop

theorem diff_ray (x v : Config n d) (t : ℝ) (i : Slot G d) :
    diff (ray x v t) i = diff x i + t * diff v i := by
  unfold diff ray
  ring

theorem diff_cont (i : Slot G d) : Continuous (fun x => diff x i) := by
  unfold diff
  fun_prop

private theorem avoid (L : Config n d → ℝ)
    (linear : ∀ x y t, L (ray x y t) = L x + t * L y)
    (nonzero : ∃ y, L y ≠ 0) : Dense {x | L x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  by_cases e : L x = 0
  · obtain ⟨y,hy⟩ := nonzero
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ray x y t ∈ U :=
      ((ray_cont x y).continuousAt (x := 0)).preimage_mem_nhds
        (ho.mem_nhds (by simpa))
    obtain ⟨t,ht,hn⟩ := ((ev.filter_mono (nhdsWithin_le_nhds :
      𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).and eventually_mem_nhdsWithin).exists
    refine ⟨_,ht,?_⟩
    change L (ray x y t) ≠ 0
    rw [linear,e,zero_add]
    exact mul_ne_zero hn hy
  · exact ⟨x,hx,e⟩

def spike (i : Fin n) (k : Fin d) : Config n d :=
  fun j l => if i = j ∧ k = l then 1 else 0

theorem spike_src (i : Slot G d) : diff (spike (src i.1) i.2) i = 1 := by
  have h : src i.1 ≠ dst i.1 := i.1.property.1.ne
  simp [diff,spike,h]

theorem spike_dst (i : Slot G d) : diff (spike (dst i.1) i.2) i = -1 := by
  have h : dst i.1 ≠ src i.1 := i.1.property.1.ne'
  simp [diff,spike,h]

theorem separate_slots (i j : Slot G d) (ne : i ≠ j) :
    ∃ v : Config n d, diff v i ≠ 0 ∧ diff v j = 0 := by
  by_cases h : diff (spike (src i.1) i.2) j = 0
  · exact ⟨_,by rw [spike_src]; exact one_ne_zero,h⟩
  by_cases h' : diff (spike (dst i.1) i.2) j = 0
  · exact ⟨_,by rw [spike_dst]; norm_num,h'⟩
  exfalso
  apply ne
  have get (a : Fin n) (hh : diff (spike a i.2) j ≠ 0) :
      (a = src j.1 ∨ a = dst j.1) ∧ i.2 = j.2 := by
    by_cases hk : i.2 = j.2
    · refine ⟨?_,hk⟩
      by_contra! m
      simp [diff, spike, m.1, m.2] at hh
    · simp [diff,spike,hk] at hh
  obtain ⟨ha,hk⟩ := get _ h
  obtain ⟨hb,_⟩ := get _ h'
  refine Prod.ext (edge_inj (Sym2.eq_iff.mpr ?_)) hk
  have ni : src i.1 ≠ dst i.1 := i.1.property.1.ne
  rcases ha with h1|h1 <;> rcases hb with h2|h2
  · exact (ni (h1.trans h2.symm)).elim
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h1,h2⟩
  · exact (ni (h1.trans h2.symm)).elim

theorem strict_dense (G : Graph n) (d : ℕ) :
    Dense {x : Config n d | ∀ i : Slot G d, diff x i ≠ 0} := by
  rw [setOf_forall]
  apply dense_iInter_of_isOpen
  · exact fun i => isOpen_ne_fun (diff_cont i) continuous_const
  intro i
  exact avoid _ (fun x y t => diff_ray x y t i)
    ⟨spike (src i.1) i.2, by rw [spike_src]; exact one_ne_zero⟩

theorem ray_in_open {U : Set (Config n d)} (ho : IsOpen U) (hne : U.Nonempty) (G : Graph n) :
    ∃ x ∈ U, ∃ v : Config n d, (∀ i : Slot G d, diff v i ≠ 0) ∧
      (∀ i : Slot G d, 0 < diff x i / diff v i) ∧
      Injective (fun i : Slot G d => -(diff x i / diff v i)) := by
  obtain ⟨v,hv,hvu⟩ := (strict_dense G d).exists_mem_open ho hne
  change ∀ i : Slot G d, diff v i ≠ 0 at hv
  let L := fun (i : Slot G d) (x : Config n d) => diff x i / diff v i
  let cuts := fun ij : {ij : Slot G d × Slot G d // ij.1 ≠ ij.2} =>
    {x : Config n d | L ij.val.1 x - L ij.val.2 x ≠ 0}
  have lc (i : Slot G d) : Continuous (L i) := (diff_cont i).div_const _
  have hd : Dense (⋂ ij, cuts ij) := by
    apply dense_iInter_of_isOpen
    · exact fun ij => isOpen_ne_fun ((lc _).sub (lc _)) continuous_const
    intro ij
    apply avoid
    · intro x y t
      simp only [L,diff_ray]
      ring
    obtain ⟨u,hu,hz⟩ := separate_slots _ _ ij.property
    refine ⟨u,?_⟩
    simp only [L,hz,zero_div,sub_zero]
    exact div_ne_zero hu (hv _)
  have pos : IsOpen (⋂ i, {x | 0 < L i x}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (lc i)
  obtain ⟨x,hx,hxu,hs⟩ := hd.exists_mem_open (ho.inter pos)
    ⟨v,hvu,mem_iInter.mpr fun i => show 0 < L i v by simp [L,hv]⟩
  refine ⟨x,hxu,v,hv,fun i => mem_iInter.mp hs i,?_⟩
  intro i j eq
  by_contra hn
  exact (mem_iInter.mp hx ⟨(i,j),hn⟩) (sub_eq_zero.mpr (neg_injective eq))

end Rigidity
