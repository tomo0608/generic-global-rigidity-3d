import Rigidity.PowerSeparation
import Rigidity.Line
import Mathlib.Algebra.Polynomial.Eval.Defs
open Filter Topology Set Function Polynomial
open scoped Classical
noncomputable section
namespace Rigidity

def analyticRing : Subring (ℝ → ℝ) where
  carrier := {f | AnalyticAt ℝ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  neg_mem' := fun h => AnalyticAt.neg h
  add_mem' := fun h k => AnalyticAt.add h k
  mul_mem' := fun h k => AnalyticAt.mul h k

def curveEval (t v : ℝ) : Polynomial analyticRing →+* ℝ :=
  eval₂RingHom ((Pi.evalRingHom (fun _ : ℝ => ℝ) t).comp analyticRing.subtype) v

def PolyCurve (f : ℝ → ℝ → ℝ) :=
  ∃ P : Polynomial analyticRing, ∀ t v, curveEval t v P = f t v

namespace PolyCurve
variable {f g : ℝ → ℝ → ℝ}
lemma const {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) : PolyCurve (fun t _ => a t) := by
  refine ⟨C ⟨a,ha⟩,fun t v => ?_⟩
  simp [curveEval]

lemma var : PolyCurve (fun _ v => v) := by
  exact ⟨X,by simp [curveEval]⟩

lemma add (hf : PolyCurve f) (hg : PolyCurve g) : PolyCurve (fun t v => f t v + g t v) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,by simp [hP,hQ]⟩

lemma mul (hf : PolyCurve f) (hg : PolyCurve g) : PolyCurve (fun t v => f t v * g t v) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,by simp [hP,hQ]⟩

lemma sum {α : Type} (S : Finset α) {F : α → ℝ → ℝ → ℝ} (h : ∀ i ∈ S, PolyCurve (F i)) :
    PolyCurve (fun t v => ∑ i ∈ S, F i t v) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const analyticAt_const
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod {α : Type} (S : Finset α) {F : α → ℝ → ℝ → ℝ} (h : ∀ i ∈ S, PolyCurve (F i)) :
    PolyCurve (fun t v => ∏ i ∈ S, F i t v) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const analyticAt_const
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem substitute (h : PolyCurve f) {s : ℝ} (hs : Irrational s)
    (zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t (t ^ s) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, f t v = 0 := by
  obtain ⟨P,hP⟩ := h
  let A := fun i => (P.coeff i).val
  have repr (t v) : ∑ i ∈ P.support, v ^ i * A i t = f t v := by
    rw [← hP]
    change _ = eval₂ _ _ P
    rw [eval₂_eq_sum,Polynomial.sum_def]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have he := irrational_substitution hs P.support A (fun i _ => (P.coeff i).property)
    (zero.mono fun t ht => (repr t _).trans ht)
  exact he.mono fun t ht v => (repr t v).symm.trans (ht v)
end PolyCurve

theorem specialize_shifts {ι : Type} [DecidableEq ι] {s : ℝ}
    (P : ℝ → (ι → ℝ) → ℝ)
    (an : ∀ t (g : ℝ → ι → ℝ), (∀ j, AnalyticAt ℝ (fun r => g r j) t) →
      AnalyticAt ℝ (fun r => P r (g r)) t)
    (split : ∀ (c : ℝ) (i : ι) (g : ℝ → ℝ → ι → ℝ),
      (∀ t v, g t v i = v) →
      (∀ j, j ≠ i → ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ ∀ t v, g t v j = a t) →
      (∀ᶠ t in 𝓝[>] (0:ℝ), P (t+c) (g t (t^s)) = 0) →
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, P (t+c) (g t v) = 0)
    (r : ι → ℝ) (hr : Injective r) (a : ι → ℝ) (S : Finset ι) (b : ℝ)
    (hb : ∀ i ∈ S, r i < b)
    (zero : ∀ᶠ t in 𝓝 b, P t (fun i => if i ∈ S then (t-r i)^s else a i) = 0) :
    ∀ t, P t a = 0 := by
  revert b
  refine Finset.strongInductionOn S ?_
  intro S ih b hb zero
  by_cases empty : S = ∅
  · have h : AnalyticOnNhd ℝ (fun t => P t a) univ :=
      fun t _ => an t (fun _ => a) (fun _ => analyticAt_const)
    have z : ∀ᶠ t in 𝓝 b, P t a = 0 := by simpa [empty] using zero
    exact fun t => h.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ b) z (mem_univ t)
  obtain ⟨i,hi,hm⟩ := S.exists_max_image r (Finset.nonempty_iff_ne_empty.mpr empty)
  let c := r i
  let f := fun (t : ℝ) (j : ι) => if j ∈ S then (t-r j)^s else a j
  have analytic : AnalyticOnNhd ℝ (fun t => P t (f t)) (Ioi c) := by
    intro u hu
    apply an u f
    intro j
    by_cases hj : j ∈ S
    · simpa only [f,if_pos hj] using analytic_shift_pow ((hm j hj).trans_lt hu) s
    simp only [f,if_neg hj]
    exact analyticAt_const
  have ident := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (show b ∈ Ioi c from hb i hi) zero
  have lower : ∀ j ∈ S.erase i, r j < c := by
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hm j hj) (hr.ne hne)
  let g := fun (t v : ℝ) => update (f (t+c)) i v
  have off (j) (ji : j ≠ i) : ∃ a : ℝ → ℝ, AnalyticAt ℝ a 0 ∧ ∀ t v, g t v j = a t := by
    refine ⟨fun t => f (t+c) j,?_,by simp [g,ji]⟩
    by_cases hj : j ∈ S
    · have l := lower j (Finset.mem_erase.mpr ⟨ji,hj⟩)
      have aa : AnalyticAt ℝ (fun t : ℝ => t+c) 0 := analyticAt_id.add analyticAt_const
      have z := (analytic_shift_pow (a := r j) (t := (0:ℝ)+c)
        (by simpa using l) s).comp (f := fun t : ℝ => t + c) aa
      simpa only [f,if_pos hj,comp_def] using z
    simp only [f,if_neg hj]
    exact analyticAt_const
  have rel : ∀ᶠ t in 𝓝[>] (0:ℝ), P (t+c) (g t (t^s)) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have eq : g t (t^s) = f (t+c) := by
      have v : f (t+c) i = t^s := by simp [f,hi,c]
      exact v ▸ update_eq_self i (f (t+c))
    rw [eq]
    exact ident (show t+c ∈ Ioi c from lt_add_of_pos_left c (show 0 < t from ht))
  have z := split c i g (by simp [g]) off rel
  apply ih (S.erase i) (Finset.erase_ssubset hi) c lower
  have lim : Tendsto (fun t : ℝ => t - c) (𝓝 c) (𝓝 0) := by
    simpa using (continuousAt_id (x := c)).sub (continuousAt_const (y := c)) |>.tendsto
  filter_upwards [lim.eventually z] with t h
  have e := h (a i)
  simp only [g,sub_add_cancel] at e
  refine Eq.trans (congrArg (P t) ?_) e
  funext j
  by_cases hj : j = i
  · subst j; simp
  simp [hj,f]

theorem irrational_shifts {ι : Type} [DecidableEq ι] {s : ℝ} (hs : Irrational s)
    (P : ℝ → (ι → ℝ) → ℝ)
    (an : ∀ t (g : ℝ → ι → ℝ), (∀ j, AnalyticAt ℝ (fun r => g r j) t) →
      AnalyticAt ℝ (fun r => P r (g r)) t)
    (poly : ∀ c (g : ℝ → ℝ → ι → ℝ), (∀ j, PolyCurve (fun t v => g t v j)) →
      PolyCurve (fun t v => P (t+c) (g t v)))
    (r : ι → ℝ) (hr : Injective r) (a : ι → ℝ) (S : Finset ι) (b : ℝ)
    (hb : ∀ i ∈ S, r i < b)
    (zero : ∀ᶠ t in 𝓝 b, P t (fun i => if i ∈ S then (t-r i)^s else a i) = 0) :
    ∀ t, P t a = 0 := by
  refine specialize_shifts (s := s) P an ?_ r hr a S b hb zero
  intro c i g hon off rel
  refine PolyCurve.substitute (f := fun t v => P (t+c) (g t v)) ?_ hs rel
  apply poly
  intro j
  by_cases h : j = i
  · subst j; simp only [hon]; exact PolyCurve.var
  obtain ⟨f,hf,eq⟩ := off j h
  simp only [eq]
  exact PolyCurve.const hf
end Rigidity
