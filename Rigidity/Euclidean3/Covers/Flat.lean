module

public import Rigidity.Euclidean3.Covers.FlatRestore
public import Rigidity.Euclidean3.Covers.CoverLift

@[expose] public section

/-! A Euclidean proof of the flat formula, following the induction of
Clinch–Jackson–Tanigawa, Theorem 6.3 (arXiv:1911.00207). The simplicial
vertex comes from a localized dual rank count and differentiated motions.
The only hypothesis is that cyclic flats are unions of five-cliques.
We derive that property from the sequence test, and recover the converse. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
open Flat

/-- Euclidean analogue of CJT Corollary 5.2. -/
def CyclicCliques : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)),
    RankClosure V (euclideanRank V) (edges G V) = edges G V →
    (∀ e ∈ edges G V, euclideanRank V ((edges G V).erase e) = euclideanRank V (edges G V)) →
    Rich G V

theorem cyclic_cliques_of_sequence (seq : SequenceSufficiency) : CyclicCliques :=
  fun _ _ => rich_of_cyclic seq

theorem flat_of_cyclic (cyclic : CyclicCliques) {n} (V : Finset (Fin n)) :
    FlatFormula V (euclideanRank V) := by
  suffices cert : ∀ F ⊆ pairs V, RankClosure V (euclideanRank V) F = F →
      ∃ L, Certificate V F L by
    intro F fs flat
    obtain ⟨L,h⟩ := cert F fs flat
    obtain ⟨sh,eq⟩ := h.sharp fs flat
    exact ⟨L,sh,h.maximal,eq⟩
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro fs flat
    rcases eq_empty_or_nonempty F with eq|ne
    · subst F
      refine ⟨[],⟨by simp,by simp,by simp⟩,by simp,?_,?_⟩
      · intro X xs xn xp
        have k := pairs_twice X
        rw [subset_empty.mp xp] at k
        have h := Nat.mul_le_mul_right X.card xn
        simp only [card_empty] at k
        omega
      simp [value,multiplicity,covered]
    by_cases cyc : ∀ e ∈ F, euclideanRank V (F.erase e) = euclideanRank V F
    · let G := graphOf F
      have eq : edges G V = F := graph_edges fs
      have flat' : RankClosure V (euclideanRank V) (edges G V) = edges G V := by rwa [eq]
      have ri := cyclic G V flat' (by rwa [eq])
      obtain ⟨v,hv,size,cl⟩ := simplicial ri (by rwa [eq]) flat'
      have big : 5 ≤ V.card := by
        have h := size.trans (card_le_card (show nbr G V v ⊆ V.erase v from nbr_subset))
        rw [card_erase_of_mem hv] at h
        omega
      have drop : edges G (V.erase v) = F ∩ pairs (V.erase v) := by
        rw [← eq]
        ext x
        simp only [edges,mem_filter,mem_inter]
        have inc : x ∈ pairs (V.erase v) → x ∈ pairs V := fun h => pairs_mono (erase_subset _ _) h
        tauto
      have strict : edges G (V.erase v) ⊂ F := by
        rw [drop]
        refine ⟨inter_subset_left,fun rev => ?_⟩
        obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) size)
        obtain ⟨iv,adj⟩ := mem_filter.mp hi
        have m : pairOf v i ∈ F := eq ▸ pair_edge hv iv adj
        have h := mem_product.mp (mem_filter.mp (mem_inter.mp (rev m)).2).1
        rcases le_total v i with l|l
        · simpa [pairOf,min_eq_left l] using (mem_erase.mp h.1).1
        simpa [pairOf,max_eq_left l] using (mem_erase.mp h.2).1
      obtain ⟨L,c⟩ := ih _ strict (Subset.trans strict.1 fs) (by
        rw [drop]
        exact vertex_flat fs flat hv big)
      rw [← eq]
      exact Flat.restore hv ri flat' size cl c
    push_neg at cyc
    obtain ⟨e,he,lt⟩ := cyc
    obtain ⟨L,c⟩ := ih _ (erase_ssubset he) (Subset.trans (erase_subset _ _) fs)
      (coloop_flat fs flat he lt)
    exact ⟨L,add_coloop fs he lt c⟩

theorem flat_of_sequence (seq : SequenceSufficiency) {n} (V : Finset (Fin n)) :
    FlatFormula V (euclideanRank V) :=
  flat_of_cyclic (cyclic_cliques_of_sequence seq) V

theorem jt12_iff_flats : Source.jt12 ↔
    ∀ {n} (V : Finset (Fin n)), FlatFormula V (euclideanRank V) :=
  ⟨fun jt => flat_of_sequence (jt12_iff.mp jt),jt12_of_flats⟩

theorem jt12_iff_cyclic : Source.jt12 ↔ CyclicCliques :=
  ⟨fun jt => cyclic_cliques_of_sequence (jt12_iff.mp jt),
    fun h => jt12_of_flats (flat_of_cyclic h)⟩

theorem cover_of_sequence (seq : SequenceSufficiency) (tor : Statement.torsoCriterion) :
    Statement.coverCriterion :=
  cover_of_flats (flat_of_sequence seq) tor

theorem five_of_sequence (seq : SequenceSufficiency) (tor : Statement.torsoCriterion) :
    Statement.fiveConnected :=
  five_of_flats (flat_of_sequence seq) tor

end Rigidity.E3
