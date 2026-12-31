module

public import Rigidity.FiniteExtrema
public import Rigidity.Explicit
public import Rigidity.FourCut

@[expose] public section

open Finset Function Filter
open scoped Classical
noncomputable section
namespace Rigidity
open Four
variable {n m : ℕ} {G : Graph n} {x : Config n 3}

theorem integer_three_split [NeZero n] (hm : 2 ≤ m) (hx : AlgebraicGeneric x)
    (h : Splits G 3) :
    (IndependentAt G ((m:ℝ)+1) x ↔ Forests G 3) ∧
    (InfRigid G ((m:ℝ)+1) x ↔ Packs G 3) ∧
    (Local G ((m:ℝ)+1) x ↔ Packs G 3) := by
  have ri : InfRigid G ((m:ℝ)+1) x ↔ Packs G 3 := by
    refine ⟨InfRigid.packs,?_⟩
    intro ht
    obtain ⟨H,le,g,hg,kill⟩ := tree_weights ht
    exact InfRigid.mono (H := H)
      (kills_of_full kill hg (split_independent hm hx (h.mono le))) le
  exact ⟨⟨necessary_forests,fun _ => split_independent hm hx h⟩,ri,
    (integer_local_iff m hm hx).trans ri⟩

def HardSet (G : Graph n) (S : Finset (Fin n)) :=
  6 < S.card ∧ (∀ A : Finset (Fin n), A.Nonempty → A ⊂ S → 3 < (crossing G S A).card) ∧
    ∃ v ∈ S, (fan G S v).card < 6

theorem obstruction_three (hm : 2 ≤ m) (hx : AlgebraicGeneric x)
    (hf : Forests G 3) (bad : ¬ IndependentAt G ((m:ℝ)+1) x) :
    ∃ S : Finset (Fin n), HardSet G S ∧ ¬ Solvable G ((m:ℝ)+1) x S ∧
      ∀ A ⊂ S, Solvable G ((m:ℝ)+1) x A := by
  let P := Solvable G ((m:ℝ)+1) x
  have b : ¬ P univ := by
    intro ok
    apply bad
    apply fullRows_iff_surjective.mpr
    intro r
    obtain ⟨u,hu⟩ := ok r
    exact ⟨u,funext fun e => hu e (in_inside.mpr ⟨mem_univ _,mem_univ _⟩)⟩
  obtain ⟨S,fail,minimal⟩ := Rigidity.minimal_in {A | ¬ P A}
    (Set.toFinite _) ⟨univ,b⟩
  have smaller (A) (lt : A ⊂ S) : P A := by
    by_contra no
    exact lt.2 (minimal A no lt.1).le
  have big : 6 < S.card := lt_of_not_ge fun le => fail (small_solvable hm hx S le)
  obtain ⟨g,hg⟩ := forest_formal hf
  refine ⟨S,⟨big,?_,low_fan hg (card_pos.mp (by omega : 0 < S.card))⟩,fail,smaller⟩
  intro A ha lt
  apply lt_of_not_ge
  intro cut
  obtain ⟨a,ha⟩ := ha
  have lt' : S \ A ⊂ S := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (lt.1 ha))).2 ha⟩
  exact fail (cut_solvable hm hx cut (smaller _ lt) (smaller _ lt'))

lemma HardSet.degree {S : Finset (Fin n)} (h : HardSet G S) :
    ∃ v ∈ S, (fan G S v).card = 4 ∨ (fan G S v).card = 5 := by
  obtain ⟨big,cuts,v,hv,lt⟩ := h
  have sub : {v} ⊂ S := ssubset_iff_of_subset (singleton_subset_iff.mpr hv) |>.mpr (by
    by_contra! he
    have b : S ⊆ {v} := fun i hi => he i hi
    have le := card_le_card b
    simp at le
    omega)
  have le : crossing G S {v} ⊆ fan G S v := by
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨a,?_⟩
    by_contra! no
    exact b (by simp [Ne.symm no.1,Ne.symm no.2])
  have lo := (cuts _ (singleton_nonempty v) sub).trans_le (card_le_card le)
  exact ⟨v,hv,by omega⟩

def Extension (t : ℕ) : Prop :=
  ∀ {n m : ℕ} {G : Graph n} {x : Config n 3}, 2 ≤ m → AlgebraicGeneric x → Forests G 3 →
    ∀ S : Finset (Fin n), HardSet G S → ∀ v ∈ S, (fan G S v).card = t →
      (∀ A ⊂ S, Solvable G ((m:ℝ)+1) x A) → Solvable G ((m:ℝ)+1) x S

theorem integer_three_of_extensions (four : Extension 4) (five : Extension 5) :
    Targets.IntegerThree := by
  apply integer_three_of_independence
  intro n hn G m hm x hx hf
  by_contra bad
  obtain ⟨S,h,fail,smaller⟩ := obstruction_three hm hx hf bad
  obtain ⟨v,hv,deg⟩ := h.degree
  apply fail
  rcases deg with e|e
  · exact four hm hx hf S h v hv e smaller
  · exact five hm hx hf S h v hv e smaller
end Rigidity
