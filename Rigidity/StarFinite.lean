import Rigidity.StarOpen
import Rigidity.StarCase2
import Rigidity.StarCase3
import Rigidity.StarCase4
import Rigidity.StarCase5
import Rigidity.StarCase6
import Rigidity.StarCase7
import Rigidity.StarCase8
import Rigidity.StarCase9
import Rigidity.StarCase10
import Rigidity.StarCase11
import Rigidity.StarCase12
import Rigidity.StarCase13
import Rigidity.StarCase14
import Rigidity.StarCase15
import Mathlib.Tactic.IntervalCases
namespace Rigidity.Star
open Packed

theorem finite_witness {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15) (r : Fin 6) :
    Witness m (representative r) := by
  interval_cases m
  · exact all_2 r
  · exact all_3 r
  · exact all_4 r
  · exact all_5 r
  · exact all_6 r
  · exact all_7 r
  · exact all_8 r
  · exact all_9 r
  · exact all_10 r
  · exact all_11 r
  · exact all_12 r
  · exact all_13 r
  · exact all_14 r
  · exact all_15 r

theorem finite_five {n m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15) (s : Pattern)
    {x : Config n 3} (hx : AlgebraicGeneric x) {u : Fin 5 → Fin n}
    (hu : Function.Injective u) (a b g : Direction ℝ) (hg : full g a b ≠ 0) :
    ∃ y, full (power m s (x ∘ u) y) a b ≠ 0 :=
  six_suffice (finite_witness lo hi) s (restrict_generic hx hu) a b g hg

theorem finite_four {n m : ℕ} (hn : 4 < n) (lo : 2 ≤ m) (hi : m ≤ 15)
    (s : Fin 4 → Fin 3 → Bool) {x : Config n 3} (hx : AlgebraicGeneric x)
    {u : Fin 4 → Fin n} (hu : Function.Injective u)
    (v : Fin 3 → Fin 3 → ℝ) (q : Quad ℝ) (hq : (fourMat q v).det ≠ 0) :
    ∃ y : Point 3, (fourMat (fun i k =>
      (if s i k then (-1:ℝ) else 1) * (y k - x (u i) k)^m) v).det ≠ 0 := by
  obtain ⟨t,ht,et⟩ := extend_four hn hu
  let signs : Pattern := Fin.snoc s (fun _ => false)
  obtain ⟨y,hy⟩ := six_four (finite_witness lo hi) signs (restrict_generic hx ht) v q hq
  refine ⟨y,?_⟩
  unfold firstFour power at hy
  simpa only [Function.comp_apply,et,signs,Fin.snoc_castSucc] using hy

theorem simultaneous_five {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15)
    {x : Config 5 3} (hx : AlgebraicGeneric x)
    (a b g : Direction ℝ) (hg : full g a b ≠ 0) :
    Dense {y | ∀ s : Pattern, full (power m s x y) a b ≠ 0} := by
  have h (s : Pattern) := dense_full m s x a b (six_suffice (finite_witness lo hi) s hx a b g hg)
  rw [show {y | ∀ s : Pattern, full (power m s x y) a b ≠ 0} =
      ⋂ s : Pattern, {y | full (power m s x y) a b ≠ 0} by ext; simp]
  exact dense_iInter_of_isOpen (fun s => (h s).1) (fun s => (h s).2)

theorem simultaneous_four {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15)
    {x : Config 5 3} (hx : AlgebraicGeneric x)
    (a : Fin 3 → Fin 3 → ℝ) (q : Quad ℝ) (hq : (fourMat q a).det ≠ 0) :
    Dense {y | ∀ s : Pattern, (fourMat (firstFour (power m s x y)) a).det ≠ 0} := by
  have h (s : Pattern) := dense_four m s x a (six_four (finite_witness lo hi) s hx a q hq)
  rw [show {y | ∀ s : Pattern, (fourMat (firstFour (power m s x y)) a).det ≠ 0} =
      ⋂ s : Pattern, {y | (fourMat (firstFour (power m s x y)) a).det ≠ 0} by ext; simp]
  exact dense_iInter_of_isOpen (fun s => (h s).1) (fun s => (h s).2)
end Rigidity.Star
