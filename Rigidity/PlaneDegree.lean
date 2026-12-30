import Rigidity.PowerDegree
import Rigidity.PlaneChamber
open Matrix Function Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ}

lemma det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    {A : ℝ → ℝ → Matrix ι ι ℝ}
    (h : ∀ i j, PolyBound (d i) (fun t v => A t v i j)) :
    PolyBound (∑ i, d i) (fun t v => (A t v).det) := by
  simp only [Matrix.det_apply']
  apply PolyBound.sum
  intro π
  apply PolyBound.left (PolyBound.const analyticAt_const)
  have eq : (∑ i, d (π i)) = ∑ i, d i := Equiv.sum_comp π d
  rw [← eq]
  exact PolyBound.prod (fun i => d (π i)) (fun i => h _ _)

theorem cleared_bound (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) (x u : Config n 2) (c : ℝ)
    (i : Slot G 2) (g : ℝ → ℝ → Slot G 2 → ℝ)
    (hg : ∀ j, PolyBound (if j.1 = i.1 then 1 else 0) (fun t w => g t w j)) :
    PolyBound (n - cc G - 1)
      (fun t w => (clearedMatrix e W a v (x + (t+c) • u) (g t w)).det) := by
  let d := fun j : Edge G => if j = i.1 then 1 else 0
  have eq : (∑ j : Fin (n - cc G - 1), (1:ℕ)) = n - cc G - 1 := by simp
  refine PolyBound.mono (det_bound (fun _ => 1) ?_) eq.le
  intro l j
  simp only [clearedMatrix,of_apply,cofactor,LinearMap.coe_mk,AddHom.coe_mk]
  have one : (∑ f, d f) = 1 := by simp [d]
  refine PolyBound.mono (det_bound d ?_) one.le
  intro r m
  simp only [updateCol_apply]
  by_cases hm : m = e
  · simp only [if_pos hm]
    have q : PolyBound 0 (fun t : ℝ => fun _ : ℝ =>
        ∏ b ∈ Finset.univ.erase r, diff (x + (t+c) • u) (b,0)) := by
      apply PolyBound.const
      apply Finset.analyticAt_prod
      intro b _
      exact (analytic_diff _ x u (0+c)).comp (f := fun t : ℝ => t+c)
        (analyticAt_id.add analyticAt_const)
    exact ((q.left (hg (r,0))).mul (PolyBound.const analyticAt_const)).mul
      (PolyBound.const analyticAt_const)
  simp only [if_neg hm,test,of_apply,rate]
  apply PolyBound.sum
  intro k
  exact (hg (r,k)).mul (PolyBound.const analyticAt_const)
end Rigidity.Plane

namespace Rigidity
lemma separated_of_den (q : ℚ) {m : ℕ} (h : m < q.den) : Separated ((q : ℝ)-1) m := by
  intro i j hi hj ne z eq
  have hq : (q.den : ℝ) * (q : ℝ) = q.num := by exact_mod_cast q.den_mul_eq_num
  have a : (q.num : ℝ) * ((i : ℝ) - j) =
      (q.den : ℝ) * ((z : ℝ) + ((i : ℝ) - j)) := by
    rw [← hq]
    linear_combination (q.den : ℝ) * eq
  have b : q.num * ((i : ℤ) - j) = (q.den : ℤ) * (z + ((i : ℤ) - j)) := by exact_mod_cast a
  have d := congrArg Int.natAbs b
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at d
  have div := q.reduced.symm.dvd_of_dvd_mul_left
    (show q.den ∣ q.num.natAbs * ((i : ℤ) - j).natAbs from ⟨_,d⟩)
  have le := Nat.le_of_dvd (show 0 < ((i : ℤ) - j).natAbs by omega) div
  omega
end Rigidity
