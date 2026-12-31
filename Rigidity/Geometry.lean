module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open Finset
namespace Rigidity

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Config (n d : ℕ) := Fin n → Point d
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

variable {n d : ℕ} {G : Graph n} {p : ℝ} {x y : Config n d}

def measureP (p : ℝ) (u v : Point d) := ∑ k, |u k - v k| ^ p

def Equivalent (G : Graph n) (p : ℝ) (x y : Config n d) : Prop :=
  ∀ i j, G.Adj i j → measureP p (x i) (x j) = measureP p (y i) (y j)

def Congruent (p : ℝ) (x y : Config n d) : Prop :=
  ∃ T : Point d ≃ Point d, (∀ a b, measureP p (T a) (T b) = measureP p a b) ∧
    ∀ i, T (x i) = y i

def Global (G : Graph n) (p : ℝ) (x : Config n d) : Prop :=
  ∀ y, Equivalent G p x y → Congruent p x y

def Local (G : Graph n) (p : ℝ) (x : Config n d) : Prop :=
  ∃ U : Set (Config n d), IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, Equivalent G p x y → Congruent p x y

def Packs (G : Graph n) (d : ℕ) : Prop :=
  ∃ T : Fin d → Graph n, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
    ∀ i j, i ≠ j → ∀ a b, (T i).Adj a b → ¬ (T j).Adj a b

def Forests (G : Graph n) (d : ℕ) : Prop :=
  ∃ T : Fin d → Graph n, (∀ i, (T i).IsAcyclic) ∧
    (∀ a b, G.Adj a b ↔ ∃ i, (T i).Adj a b) ∧
    ∀ i j, i ≠ j → ∀ a b, (T i).Adj a b → ¬ (T j).Adj a b

def Redundant (G : Graph n) (d : ℕ) : Prop :=
  Packs G d ∧ ∀ e ∈ G.edgeSet, Packs (G.deleteEdges {e}) d

/-- Every bipartition of the remaining vertices is crossed by an edge. -/
def TwoConnected (G : Graph n) : Prop :=
  3 ≤ n ∧ ∀ (c : Fin n) (S : Set (Fin n)), c ∉ S →
    ∀ a ∈ S, ∀ b ∉ S, b ≠ c → ∃ i ∈ S, ∃ j ∉ S, j ≠ c ∧ G.Adj i j

theorem Global.localRigidity (h : Global G p x) : Local G p x :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun y _ => h y⟩

theorem Congruent.pair (h : Congruent p x y) (a b : Fin n) :
    measureP p (y a) (y b) = measureP p (x a) (x b) := by
  obtain ⟨T, hT, rflT⟩ := h
  rw [← rflT a, ← rflT b, hT]

theorem Global.mono {H : Graph n} (h : Global G p x) (le : G ≤ H) :
    Global H p x :=
  fun y hy => h y fun i j e => hy i j (le e)

theorem Local.mono {H : Graph n} (h : Local G p x) (le : G ≤ H) :
    Local H p x := by
  obtain ⟨U, ho, hx, hu⟩ := h
  exact ⟨U, ho, hx, fun y hy eqv => hu y hy fun i j e => eqv i j (le e)⟩

def flipPart (x : Config n d) (S : Set (Fin n)) (c : Fin n) (k : Fin d) :
    Config n d := by
  classical
  exact fun i l => if i ∈ S ∧ l = k then 2 * x c l - x i l else x i l

theorem flip_equivalent {S : Set (Fin n)} {c : Fin n} (k : Fin d)
    (cut : ∀ i ∈ S, ∀ j ∉ S, j ≠ c → ¬ G.Adj i j) :
    Equivalent G p x (flipPart x S c k) := by
  classical
  intro i j hij
  apply sum_congr rfl
  intro l _
  by_cases h : l = k
  · subst l
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [flipPart, hi, hj, and_self, ↓reduceIte]
        rw [show 2 * x c k - x i k - (2 * x c k - x j k) = -(x i k - x j k) by ring,
          abs_neg]
      · have hjc : j = c := by_contra fun hh => cut i hi j hj hh hij
        subst j
        simp [flipPart, hi, hj, show 2 * x c k - x i k - x c k = -(x i k - x c k) by ring]
        rw [abs_sub_comm]
    · by_cases hj : j ∈ S
      · have hic : i = c := by_contra fun hh => cut j hj i hi hh hij.symm
        subst i
        simp [flipPart, hi, hj, show x c k - (2 * x c k - x j k) = -(x c k - x j k) by ring]
        rw [abs_sub_comm]
      · simp [flipPart, hi, hj]
  · simp [flipPart, h]

theorem global_twoConnected (hn : 3 ≤ n) (hp : 1 < p)
    (k : Fin d) (inj : Function.Injective fun i => x i k)
    (hg : Global G p x) : TwoConnected G := by
  classical
  refine ⟨hn, ?_⟩
  intro c S hc a ha b hb hbc
  by_contra h
  have cut : ∀ i ∈ S, ∀ j ∉ S, j ≠ c → ¬ G.Adj i j :=
    fun i hi j hj he hij => h ⟨i, hi, j, hj, he, hij⟩
  have eq := (hg _ (flip_equivalent k cut)).pair a b
  unfold measureP at eq
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (fun l => |x a l - x b l| ^ p)
    (mem_univ k)] at eq
  have rest : (∑ l ∈ univ.erase k, |flipPart x S c k a l - flipPart x S c k b l| ^ p) =
      ∑ l ∈ univ.erase k, |x a l - x b l| ^ p := by
    apply sum_congr rfl
    intro l hl
    simp [flipPart, (mem_erase.mp hl).1]
  rw [rest] at eq
  have e := add_right_cancel eq
  simp only [flipPart, ha, hb, and_self, false_and, ↓reduceIte] at e
  have e' := (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) (by linarith : p ≠ 0)).mp e
  rcases abs_eq_abs.mp e' with e1 | e2
  · exact hc ((inj (show x a k = x c k by linarith)) ▸ ha)
  · exact hbc (inj (show x b k = x c k by linarith))

end Rigidity
