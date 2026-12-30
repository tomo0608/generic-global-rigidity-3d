import Rigidity.PowerSeparation
import Mathlib.Analysis.SpecialFunctions.Exp
open Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity

def ExpSum (f : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℝ), ∀ t, f t = ∑ i, a i * Real.exp (b i * t)

namespace ExpSum
variable {f g : ℝ → ℝ}

lemma atom (a b : ℝ) : ExpSum (fun t => a * Real.exp (b*t)) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => b,by simp⟩

lemma const (a : ℝ) : ExpSum (fun _ => a) := by simpa using atom a 0

lemma add (hf : ExpSum f) (hg : ExpSum g) : ExpSum (fun t => f t + g t) := by
  obtain ⟨ι,I,a,b,h⟩ := hf
  obtain ⟨κ,K,c,d,k⟩ := hg
  exact ⟨ι ⊕ κ,inferInstance,Sum.elim a c,Sum.elim b d,by simp [Fintype.sum_sum_type,h,k]⟩

lemma mul (hf : ExpSum f) (hg : ExpSum g) : ExpSum (fun t => f t * g t) := by
  obtain ⟨ι,I,a,b,h⟩ := hf
  obtain ⟨κ,K,c,d,k⟩ := hg
  refine ⟨ι × κ,inferInstance,fun i => a i.1 * c i.2,fun i => b i.1 + d i.2,fun t => ?_⟩
  dsimp only
  rw [h,k,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_mul,Real.exp_add]
  ring

lemma sum {ι : Type} (S : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ S, ExpSum (F i)) :
    ExpSum (fun t => ∑ i ∈ S, F i t) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod {ι : Type} (S : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ S, ExpSum (F i)) :
    ExpSum (fun t => ∏ i ∈ S, F i t) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma analytic (hf : ExpSum f) : AnalyticOnNhd ℝ f univ := by
  obtain ⟨ι,I,a,b,h⟩ := hf
  rw [funext h]
  intro t _
  apply Finset.analyticAt_sum
  intro i _
  exact analyticAt_const.mul (analyticAt_const.mul analyticAt_id).rexp

lemma collect (hf : ExpSum f) :
    ∃ (S : Finset ℝ) (a : ℝ → ℝ), (∀ r ∈ S, a r ≠ 0) ∧
      ∀ t, f t = ∑ r ∈ S, a r * Real.exp (r * t) := by
  obtain ⟨ι,I,a,b,h⟩ := hf
  let c := fun r => ∑ i : ι with b i = r, a i
  let T := Finset.univ.image b
  refine ⟨T.filter (fun r => c r ≠ 0),c,fun r hr => (Finset.mem_filter.mp hr).2,fun t => ?_⟩
  rw [Finset.sum_filter_of_ne (fun r _ ne => left_ne_zero_of_mul ne),h]
  have sub (i : ι) (_ : i ∈ Finset.univ) : b i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to sub]
  apply Finset.sum_congr rfl
  intro r _
  unfold c
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

lemma eventually_ne (hf : ExpSum f) {x : ℝ} (hx : f x ≠ 0) :
    ∀ᶠ t in atTop, f t ≠ 0 := by
  obtain ⟨S,a,nz,h⟩ := hf.collect
  have ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => hx (by simp [h,e])
  obtain ⟨b,hb,hi⟩ := S.exists_max_image id ne
  let F := fun r t : ℝ => a r * Real.exp ((r-b)*t)
  have lim : Tendsto (fun t => ∑ r ∈ S, F r t) atTop
      (𝓝 (∑ r ∈ S, if r = b then a b else 0)) := by
    apply tendsto_finset_sum
    intro r hr
    by_cases eq : r = b
    · subst r; simp [F]
    have neg : r-b < 0 := sub_neg.mpr (lt_of_le_of_ne (hi r hr) eq)
    have l := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg neg)
    simpa [F,eq,Function.comp_def] using l.const_mul (a r)
  simp only [Finset.sum_ite_eq',if_pos hb] at lim
  filter_upwards [lim.eventually (isOpen_ne.mem_nhds (nz b hb))] with t ht
  have e : ∑ r ∈ S, F r t = f t * Real.exp (-(b*t)) := by
    rw [h,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    unfold F; rw [sub_mul,sub_eq_add_neg,Real.exp_add,mul_assoc]
  exact fun z => ht (by rw [e,z,zero_mul])

theorem finite_zeros (hf : ExpSum f) {x : ℝ} (hx : f x ≠ 0) :
    {t : ℝ | 1 ≤ t ∧ f t = 0}.Finite := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hf.eventually_ne hx)
  let S := {t : ℝ | 1 ≤ t ∧ f t = 0}
  have cl : IsClosed S := isClosed_Ici.inter
    (isClosed_eq (continuous_iff_continuousAt.mpr fun t =>
      (hf.analytic t (mem_univ _)).continuousAt) continuous_const)
  have sub : S ⊆ Icc 1 b := fun t ht => ⟨ht.1,le_of_not_ge fun ge => hb t ge ht.2⟩
  apply (isCompact_Icc.of_isClosed_subset cl sub).finite
  apply discreteTopology_subtype_iff.mpr
  intro t ht
  rw [inf_principal_eq_bot]
  by_contra hn
  have fr : ∃ᶠ z in 𝓝[≠] t, f z = 0 := by
    intro he
    exact hn (he.mono fun z hz hz' => hz hz'.2)
  exact hx (hf.analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ t) fr (mem_univ x))
end ExpSum
end Rigidity
