module

public import Rigidity.Euclidean3.LocalRigidity.Circuit

@[expose] public section

/-! The sequence characterization implies the maximality conclusion of JT.
The implication works for the explicit rank-function encoding, without
assuming an abstract basis-existence or matroid-representation theorem. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V : Finset (Fin n)} {F D : Pairs n} {r : PairRank n}

lemma K5Matroid.rank_step (m : K5Matroid V r) (ds : D ⊆ pairs V) (sub : F ⊆ D) :
    r D ≤ r F + (D \ F).card := by
  have sm := m.submod _ (Subset.trans sub ds) _ (Subset.trans (sdiff_subset (t := F)) ds)
  rw [union_sdiff_of_subset sub] at sm
  have h := m.bound (D \ F) (Subset.trans sdiff_subset ds)
  omega

lemma K5Matroid.basis (m : K5Matroid V r) (fs : F ⊆ pairs V) :
    ∃ B ⊆ F, r B = B.card ∧ B.card = r F := by
  induction F using Finset.induction_on with
  | empty =>
    have h := m.bound ∅ fs
    simp only [card_empty,Nat.le_zero] at h
    exact ⟨∅,Subset.refl _,h,h.symm⟩
  | @insert e F out ih =>
    have ss := Subset.trans (subset_insert e F) fs
    obtain ⟨B,sub,ind,eq⟩ := ih ss
    by_cases same : r (insert e F) = r F
    · exact ⟨B,Subset.trans sub (subset_insert _ _),ind,eq.trans same.symm⟩
    have eb : e ∉ B := fun h => out (sub h)
    have ins : insert e B ⊆ insert e F := insert_subset_insert e sub
    have small := Subset.trans ins fs
    have a := m.submod _ ss _ small
    have b := m.bound _ small
    have c := m.mono _ _ (subset_insert e F) fs
    have d := m.mono _ _ ins fs
    have eq₁ : F ∪ insert e B = insert e F := by
      rw [union_insert,union_eq_left.mpr sub]
    have eq₂ : F ∩ insert e B = B := by
      refine Subset.antisymm ?_ (subset_inter sub (subset_insert _ _))
      intro t ht
      obtain ⟨f,h⟩ := mem_inter.mp ht
      exact (mem_insert.mp h).resolve_left fun z => out (z ▸ f)
    rw [eq₁,eq₂] at a
    rw [card_insert_of_notMem eb] at b
    refine ⟨insert e B,ins,?_⟩
    rw [card_insert_of_notMem eb]
    omega

def SequenceSufficiency : Prop :=
  ∀ {n} (V : Finset (Fin n)) (F : Pairs n), F ⊆ pairs V →
    SequenceTest V F → euclideanRank V F = F.card

theorem jt12_iff : Source.jt12 ↔ SequenceSufficiency := by
  exact ⟨fun h _ V F sub => (h V F sub).mpr,
    fun h _ V F sub => ⟨jt12_forward sub,h V F sub⟩⟩

theorem jt11_of_sequence (h : SequenceSufficiency) : Source.jt11 := by
  intro n V
  refine ⟨euclidean_matroid V,?_⟩
  intro r m F sub
  obtain ⟨B,bs,ind,eq⟩ := m.basis sub
  have b := h V B (Subset.trans bs sub) (sequence_necessary m (Subset.trans bs sub) ind)
  exact eq.symm.le.trans (b.symm.le.trans (rank_inc bs sub))

lemma K5Matroid.closure_sub (_m : K5Matroid V r) (fs : F ⊆ pairs V) :
    F ⊆ RankClosure V r F := by
  intro e he
  exact mem_filter.mpr ⟨fs he,by rw [insert_eq_of_mem he]⟩

lemma K5Matroid.closure_rank (m : K5Matroid V r) (fs : F ⊆ pairs V) :
    r (RankClosure V r F) = r F := by
  suffices h : ∀ D ⊆ RankClosure V r F, r (D ∪ F) = r F by
    simpa [union_eq_left.mpr (m.closure_sub fs)] using h _ (Subset.refl _)
  intro D ds
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D _ ih =>
    have h := ih (Subset.trans (subset_insert _ _) ds)
    have es := mem_filter.mp (ds (mem_insert_self e D))
    have df := union_subset (Subset.trans (subset_insert _ _) (Subset.trans ds (filter_subset _ _))) fs
    have ef := insert_subset es.1 fs
    have sm := m.submod _ df _ ef
    have lo := m.mono F _ (subset_inter subset_union_right (subset_insert e F))
      (Subset.trans inter_subset_right ef : (D ∪ F) ∩ insert e F ⊆ pairs V)
    rw [union_insert,union_eq_left.mpr subset_union_right] at sm
    have hi := m.mono F _ (Subset.trans subset_union_right (subset_insert e (D ∪ F)))
      (insert_subset es.1 df)
    rw [insert_union]
    omega

lemma K5Matroid.closure_flat (m : K5Matroid V r) (fs : F ⊆ pairs V) :
    RankClosure V r (RankClosure V r F) = RankClosure V r F := by
  have cs : RankClosure V r F ⊆ pairs V := filter_subset _ _
  refine Subset.antisymm ?_ (m.closure_sub cs)
  intro e he
  obtain ⟨ev,eq⟩ := mem_filter.mp he
  have le := m.mono _ _ (insert_subset_insert (a := e) (m.closure_sub fs)) (insert_subset ev cs)
  rw [eq,m.closure_rank fs] at le
  exact mem_filter.mpr ⟨ev,le_antisymm le (m.mono _ _ (subset_insert _ _) (insert_subset ev fs))⟩

theorem euclidean_clique_formula (jt : Source.jt11) (cjt : Source.cjt45) (cl : Source.cjt63)
    (fs : F ⊆ pairs V) :
    ∃ L : Blocks n, Shell V 2 L ∧ (∀ X, X ∈ L ↔ MaxClique V (RankClosure V (euclideanRank V) F) X) ∧
      (euclideanRank V F : ℤ) = ((RankClosure V (euclideanRank V) F \ covered L).card : ℤ) +
        value V L := by
  have m := euclidean_matroid V
  obtain ⟨L,sh,mc,eq⟩ := flat_transfer jt cjt cl V (RankClosure V (euclideanRank V) F) (filter_subset _ _) (m.closure_flat fs)
  rw [m.closure_rank fs] at eq
  exact ⟨L,sh,mc,eq⟩

end Rigidity.E3
