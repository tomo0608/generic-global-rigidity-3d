module

public import Rigidity.Euclidean3.Geometry.Congruence

@[expose] public section

/-! Statements use concrete geometry and graph operations. The section 10
reduction below takes its named geometric and counting inputs explicitly. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V B : Finset (Fin n)}

def AllTorsos (G : Graph n) (V : Finset (Fin n)) : Prop :=
  ∀ B ⊆ V, 5 ≤ B.card → RR (torso G V B) B

def TorsoCondition (G : Graph n) (V : Finset (Fin n)) : Prop :=
  Conn G V 4 ∧ ¬ K55 G V ∧ AllTorsos G V

def Step (G : Graph n) (V : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∈ V ∧ Conn G V 4 ∧ RR G V ∧ freedom G V v ≤ 1

namespace Statement

/-- Theorem 1. -/
def torsoCriterion : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card →
    (GGR G V ↔ TorsoCondition G V)

/-- Theorem 2. -/
def elimination : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, Step G V v →
    (GGR G V ↔ ¬ K55 G V ∧ GGR (fill G {v}) (V.erase v))

/-- Theorem 17. Writing the inequality additively avoids subtraction in ℕ. -/
def freedomSum : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), Conn G V 4 → RR G V →
    (∑ v ∈ V, freedom G V v) + 10 ≤ 2 * V.card

/-- Theorem 18. -/
def fiveConnected : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), Conn G V 5 →
    (GGR G V ↔ RR G V ∧ ¬ K55 G V)

end Statement

/-- The external necessity theorem and the complete bipartite exception. -/
def Necessity : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → GGR G V →
    Conn G V 4 ∧ RR G V ∧ ¬ K55 G V

theorem torso_necessary (nec : Necessity) (hn : 5 ≤ V.card)
    (h : GGR G V) : TorsoCondition G V := by
  obtain ⟨hc,_,hk⟩ := nec _ _ hn h
  exact ⟨hc,hk,fun _ sub size => (nec _ _ size (h.torso sub)).2.1⟩

theorem five_choices (h : (∑ v ∈ V, freedom G V v) + 10 ≤ 2 * V.card) :
    5 ≤ (V.filter fun v => freedom G V v ≤ 1).card := by
  let A := V.filter fun v => freedom G V v ≤ 1
  have count : (V \ A).card + A.card = V.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have lower : (V \ A).card * 2 ≤ ∑ v ∈ V, freedom G V v := by
    calc
      _ = ∑ _v ∈ V \ A, (2 : ℕ) := by simp
      _ ≤ ∑ v ∈ V \ A, freedom G V v := by
        apply sum_le_sum
        intro v hv
        obtain ⟨mem,out⟩ := mem_sdiff.mp hv
        have : ¬ freedom G V v ≤ 1 := fun he => out (mem_filter.mpr ⟨mem,he⟩)
        omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  change 5 ≤ A.card
  omega

theorem exists_step (bound : Statement.freedomSum) (hc : Conn G V 4) (hr : RR G V) :
    ∃ v, Step G V v := by
  have h := five_choices (bound _ _ hc hr)
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) h)
  exact ⟨v,(mem_filter.mp hv).1,hc,hr,(mem_filter.mp hv).2⟩

theorem TorsoCondition.redundant (h : TorsoCondition G V) : RR G V := by
  simpa using h.2.2 V (Subset.refl V) h.1.1

theorem TorsoCondition.erase (h : TorsoCondition G V) {v} (hv : v ∈ V)
    (hn : 6 ≤ V.card) : TorsoCondition (fill G {v}) (V.erase v) := by
  have size : 5 ≤ (V.erase v).card := by rw [card_erase_of_mem hv]; omega
  have sub := erase_subset v V
  refine ⟨?_,h.1.fill_not_k55 hv,?_⟩
  · rw [← torso_erase hv]
    exact h.1.torso sub size
  intro C sc big
  rw [← torso_erase hv, torso_torso sc sub]
  exact h.2.2 C (Subset.trans sc sub) big

/-- Induction in the sufficiency direction, without any necessity input. -/
theorem torso_sufficient (peel : Statement.elimination) (bound : Statement.freedomSum)
    (h : TorsoCondition G V) : GGR G V := by
  induction V using Finset.strongInductionOn generalizing G
  rename_i V ih
  have sz := h.1.1
  by_cases eq : V.card = 5
  · exact (h.1.five_clique eq).ggr
  obtain ⟨v,step⟩ := exists_step bound h.1 h.redundant
  exact (peel G V v step).mpr ⟨h.2.1,ih _ (erase_ssubset step.1) (h.erase step.1 (by omega))⟩

theorem torso_reduction (nec : Necessity) (peel : Statement.elimination)
    (bound : Statement.freedomSum) : Statement.torsoCriterion := by
  intro n G V hn
  exact ⟨torso_necessary nec hn, torso_sufficient peel bound⟩

/-- The resulting implication in the original library's global-isometry language. -/
theorem global_reduction (nec : Necessity) (peel : Statement.elimination)
    (bound : Statement.freedomSum) (hn : 5 ≤ n) (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔ TorsoCondition G univ := by
  rw [← ggr_univ]
  exact torso_reduction nec peel bound G univ (by simpa)

end Rigidity.E3
