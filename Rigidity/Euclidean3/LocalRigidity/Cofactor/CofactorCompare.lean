module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorFinal
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorDebt
public import Rigidity.Euclidean3.Covers.NoBlocks

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {G : Graph n} {V W T : Finset (Fin n)} {v : Fin n} {F : Pairs n}

lemma rank_restrict (wv : W ⊆ V) (fs : F ⊆ pairs W) :
    euclideanRank V F = euclideanRank W F := by
  obtain ⟨p,hp⟩ := generic_exists n
  have eq : E3.flex V p F = E3.flex W p F := by
    ext u
    rw [E3.mem_flex (Subset.trans fs (pairs_mono wv)),E3.mem_flex fs]
  have a := E3.rank_null hp V F
  rw [eq] at a
  exact Nat.add_right_cancel (a.trans (E3.rank_null hp W F).symm)

/-- For independent Euclidean edges, completing any four or more neighbours
after deleting their common centre must pay for all but three spokes. -/
lemma compare_spokes (ind : euclideanRank V (edges G V) = (edges G V).card) (hv : v ∈ V)
    (ts : T ⊆ nbr G V v) (big : 4 ≤ T.card) :
    (edges G (V.erase v)).card + T.card ≤
      euclideanRank (V.erase v) (edges G (V.erase v) ∪ pairs T) + 3 := by
  let W := V.erase v
  let D := edges G W ∪ pairs T
  let S := cross {v} T
  have tw : T ⊆ W := Subset.trans ts nbr_subset
  have ws : W ⊆ V := erase_subset _ _
  have ds : D ⊆ pairs W := union_subset (filter_subset _ _) (pairs_mono tw)
  have xs : insert v T ⊆ V := insert_subset hv (Subset.trans tw ws)
  have se : S ⊆ edges G V := by
    intro e he
    obtain ⟨pe,h⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨pairs_mono (by simpa using xs : {v} ∪ T ⊆ V) pe,?_⟩
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · rw [mem_singleton.mp a]; exact (mem_filter.mp (ts b)).2
    rw [mem_singleton.mp b]; exact (mem_filter.mp (ts a)).2.symm
  have sp : S ⊆ pairs (insert v T) := by
    simpa using
      (show S ⊆ pairs ({v} ∪ T) from filter_subset _ _)
  have dis : Disjoint (edges G W) S := by
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp a).1).1
    exact (mem_filter.mp b).2.elim
      (fun x => (mem_erase.mp i).1 (mem_singleton.mp x.1))
      (fun x => (mem_erase.mp j).1 (mem_singleton.mp x.2))
  have c : S.card = T.card := by
    have d : Disjoint ({v} : Finset _) T :=
      disjoint_singleton_left.mpr (fun h => (notMem_erase v V) (tw h))
    simp [S,cross_card d]
  have sub : edges G W ∪ S ⊆ edges G V :=
    union_subset (filter_subset_filter _ (pairs_mono ws)) se
  have e := independent_sub (filter_subset _ _) ind sub
  have le := E3.rank_inc (show edges G W ∪ S ⊆ D ∪ pairs (insert v T) from
    union_subset_union subset_union_left sp) (union_subset (Subset.trans ds (pairs_mono ws)) (pairs_mono xs))
  rw [e,card_union_of_disjoint dis,c,Cyclic.fill_rank hv tw big ds subset_union_right,
    rank_restrict ws ds] at le
  exact le


lemma independent_low (ne : V.Nonempty)
    (ind : euclideanRank V (edges G V) = (edges G V).card) :
    ∃ v ∈ V, (nbr G V v).card ≤ 5 := by
  by_contra! high
  obtain ⟨v,hv⟩ := ne
  have lo : 5 ≤ V.card :=
    (high v hv).le.trans (card_le_card (filter_subset _ _))
  have c := E3.rank_inc (show edges G V ⊆ pairs V from filter_subset _ _) (Subset.refl _)
  rw [ind,clique_rank lo (Subset.refl _) (by omega)] at c
  have b : (∑ _ ∈ V, (6 : ℕ)) ≤ ∑ i ∈ V, (nbr G V i).card :=
    sum_le_sum fun i hi => high i hi
  rw [sum_const,smul_eq_mul,handshake] at b
  omega

/-- The two ways in which a star with at most five spokes can be dependent. -/
def LocalBound : Prop :=
  ∀ {n} {G : Graph n} {V : Finset (Fin n)} {v : Fin n},
    v ∈ V → (nbr G V v).card ≤ 5 →
    cofactorRank (edges G V) < cofactorRank (edges G (V.erase v)) + (nbr G V v).card →
    (∃ T ⊆ nbr G V v, T.card = 4 ∧
      cofactorRank (edges G (V.erase v) ∪ pairs T) = cofactorRank (edges G (V.erase v))) ∨
    cofactorRank (edges G (V.erase v) ∪ pairs (nbr G V v)) + 3 <
      cofactorRank (edges G (V.erase v)) + (nbr G V v).card

lemma compare_independent (local_bound : LocalBound) (ne : V.Nonempty)
    (ind : euclideanRank V (edges G V) = (edges G V).card)
    (ih : ∀ W ⊂ V, ∀ D ⊆ pairs W, euclideanRank W D = cofactorRank D) :
    (edges G V).card ≤ cofactorRank (edges G V) := by
  obtain ⟨v,hv,small⟩ := independent_low ne ind
  let W := V.erase v
  have sub : W ⊂ V := erase_ssubset hv
  have ds : edges G W ⊆ pairs W := filter_subset _ _
  have eq : cofactorRank (edges G W) = (edges G W).card := by
    rw [← ih W sub _ ds,← rank_restrict sub.1 ds]
    exact independent_sub (filter_subset _ _) ind (filter_subset_filter _ (pairs_mono sub.1))
  have cnt : (edges G W).card + (nbr G V v).card = (edges G V).card := by
    unfold W
    rw [← star_complement,← star_card hv]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have spokes (T : Finset (Fin n)) (ts : T ⊆ nbr G V v) (big : 4 ≤ T.card) :
      cofactorRank (edges G W) + T.card ≤ cofactorRank (edges G W ∪ pairs T) + 3 := by
    rw [eq,← ih W sub _ (union_subset ds (pairs_mono (Subset.trans ts nbr_subset)))]
    exact compare_spokes ind hv ts big
  by_contra! lt
  have dep : cofactorRank (edges G V) < cofactorRank (edges G W) + (nbr G V v).card := by omega
  rcases local_bound hv small dep with ⟨T,ts,sz,e⟩|e
  · have g := spokes T ts sz.ge
    change cofactorRank (edges G W ∪ pairs T) = cofactorRank (edges G W) at e
    omega
  have inc := rank_inc (show edges G W ⊆ edges G W ∪ pairs (nbr G V v) from subset_union_left)
    (union_subset ds (pairs_mono nbr_subset))
  change cofactorRank (edges G W ∪ pairs (nbr G V v)) + 3 <
    cofactorRank (edges G W) + (nbr G V v).card at e
  exact (not_le_of_gt e) (spokes _ (Subset.refl _) (by omega))

theorem compare (jt : Source.jt44) (local_bound : LocalBound) : EqualRanks := by
  intro n V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro F fs
    have top := jt11_of_sequence (jt12_iff.mp (jt12_of_jt44 jt)) V
    refine le_antisymm ?_ (top.2 _ (cofactor_matroid V) F fs)
    obtain ⟨B,bs,bi,bc⟩ := top.1.basis fs
    rw [← bc]
    refine le_trans ?_ (rank_inc bs fs)
    by_cases ne : V.Nonempty
    · have e := Flat.graph_edges (Subset.trans bs fs)
      rw [← e] at bi ⊢
      exact compare_independent local_bound ne bi ih
    have z := Subset.trans bs fs
    rw [not_nonempty_iff_eq_empty.mp ne] at z
    have : B = ∅ := by simpa [pairs] using z
    simp [this]

end Rigidity.E3.Cofactor
