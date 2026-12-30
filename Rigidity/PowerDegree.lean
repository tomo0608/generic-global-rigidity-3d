import Rigidity.PowerCurve
import Mathlib.Algebra.Polynomial.Degree.Operations
open Filter Topology Set Function Polynomial
open scoped Classical
noncomputable section
namespace Rigidity

def Separated (s : ℝ) (m : ℕ) :=
  ∀ i j : ℕ, i ≤ m → j ≤ m → i ≠ j → ∀ z : ℤ, s * i - s * j ≠ z

def PolyBound (m : ℕ) (f : ℝ → ℝ → ℝ) :=
  ∃ P : Polynomial analyticRing, P.natDegree ≤ m ∧ ∀ t v, curveEval t v P = f t v

namespace PolyBound
variable {f g : ℝ → ℝ → ℝ} {m k : ℕ}

lemma const {a : ℝ → ℝ} (ha : AnalyticAt ℝ a 0) : PolyBound 0 (fun t _ => a t) := by
  refine ⟨C ⟨a,ha⟩,by simp,fun t v => ?_⟩
  simp [curveEval]

lemma var : PolyBound 1 (fun _ v => v) := ⟨X,natDegree_X_le,by simp [curveEval]⟩

lemma mono (h : PolyBound m f) (le : m ≤ k) : PolyBound k f := by
  obtain ⟨P,d,e⟩ := h
  exact ⟨P,d.trans le,e⟩

lemma mul (hf : PolyBound m f) (hg : PolyBound k g) :
    PolyBound (m+k) (fun t v => f t v * g t v) := by
  obtain ⟨P,d,hP⟩ := hf
  obtain ⟨Q,b,hQ⟩ := hg
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add d b),by simp [hP,hQ]⟩

lemma left (hf : PolyBound 0 f) (hg : PolyBound k g) :
    PolyBound k (fun t v => f t v * g t v) := by simpa using hf.mul hg

lemma sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ → ℝ} (h : ∀ i, PolyBound m (F i)) :
    PolyBound m (fun t v => ∑ i, F i t v) := by
  choose P d eq using h
  refine ⟨∑ i, P i,natDegree_sum_le_of_forall_le _ _ (fun i _ => d i),?_⟩
  simp [map_sum,eq]

lemma prod {ι : Type} [Fintype ι] (d : ι → ℕ) {F : ι → ℝ → ℝ → ℝ}
    (h : ∀ i, PolyBound (d i) (F i)) :
    PolyBound (∑ i, d i) (fun t v => ∏ i, F i t v) := by
  choose P le eq using h
  refine ⟨∏ i, P i,(natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => le i),?_⟩
  simp [map_prod,eq]

theorem substitute (h : PolyBound m f) {s : ℝ} (hs : Separated s m)
    (zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t (t ^ s) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, f t v = 0 := by
  obtain ⟨P,d,hP⟩ := h
  let A := fun i => (P.coeff i).val
  have repr (t v) : ∑ i ∈ P.support, v ^ i * A i t = f t v := by
    rw [← hP]
    change _ = eval₂ _ _ P
    rw [eval₂_eq_sum,Polynomial.sum_def]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have le (i) (hi : i ∈ P.support) := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans d
  have eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ i ∈ P.support, t ^ (s * (i : ℝ)) * A i t = 0 := by
    filter_upwards [zero,self_mem_nhdsWithin] with t ht tp
    simpa only [Real.rpow_mul_natCast (show 0 ≤ t from le_of_lt tp)] using
      (repr t (t^s)).trans ht
  have h := separate_powers P.support (fun i => s * (i : ℝ)) A
    (fun i hi j hj => hs i j (le i hi) (le j hj)) (fun i _ => (P.coeff i).property) eq
  filter_upwards [P.support.eventually_all.mpr h] with t ht v
  rw [← repr]
  exact Finset.sum_eq_zero fun i hi => by rw [ht i hi,mul_zero]
end PolyBound
end Rigidity
