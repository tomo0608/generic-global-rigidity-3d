import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCommonRows

/-! Greedy row selection with a normalized rank oracle. The fold accepts
a row exactly when its rank gain is one. A rejected row stays redundant
after all later insertions. The list may contain repetitions. -/
open Finset
namespace Rigidity.E3.PC

variable {ι κ α : Type} [DecidableEq ι]

/-- One step of the executable row selection algorithm. -/
def testRow (rank : Finset ι → ℕ) (T : Finset ι) (i : ι) : Finset ι :=
  if rank T < rank (insert i T) then insert i T else T

noncomputable section
namespace System
variable [Fintype α] [Fintype κ] (S : System ι κ α) {U V T : Finset ι} {i : ι}

def addRow (T : Finset ι) (i : ι) := testRow S.rowRank T i

def greedyFrom (T : Finset ι) (l : List ι) := l.foldl S.addRow T

def greedyRows (l : List ι) := S.greedyFrom ∅ l

theorem addRow_gain (h : S.addRow T i ≠ T) :
    i ∉ T ∧ S.addRow T i = insert i T ∧ S.rowRank (S.addRow T i) = S.rowRank T + 1 := by
  unfold addRow testRow at h ⊢
  split_ifs at h ⊢ with e
  · exact ⟨fun m => h (insert_eq_of_mem m),rfl,S.rowRank_insert_eq e⟩
  exact (h rfl).elim

theorem addRow_skip (h : S.addRow T i = T) :
    S.rowRank (insert i T) = S.rowRank T := by
  apply le_antisymm _ (S.rowRank_mono (subset_insert i T))
  by_contra! inc
  have e : insert i T = T := by simpa [addRow,testRow,inc] using h
  exact inc.ne (congrArg S.rowRank e.symm)

theorem greedyFrom_spec (T : Finset ι) (l : List ι) :
    T ⊆ S.greedyFrom T l ∧ S.greedyFrom T l ⊆ T ∪ l.toFinset ∧
      S.rowRank (S.greedyFrom T l) = S.rowRank (T ∪ l.toFinset) ∧
      (S.greedyFrom T l).card + S.rowRank T = T.card + S.rowRank (S.greedyFrom T l) := by
  induction l generalizing T with
  | nil => simp [greedyFrom]
  | cons i l ih =>
    have step : S.greedyFrom T (i :: l) = S.greedyFrom (S.addRow T i) l := rfl
    rw [step,List.toFinset_cons,union_insert]
    by_cases e : S.addRow T i = T
    · rw [e,S.rowRank_closed_mono (subset_union_left (s₂ := l.toFinset)) (S.addRow_skip e)]
      obtain ⟨s,t,a,b⟩ := ih T
      exact ⟨s,Subset.trans t (subset_insert _ _),a,b⟩
    obtain ⟨ne,f,g⟩ := S.addRow_gain e
    rw [f] at g ⊢
    obtain ⟨s,t,a,b⟩ := ih (insert i T)
    rw [insert_union] at t a
    rw [card_insert_of_not_mem ne,g] at b
    exact ⟨Subset.trans (subset_insert _ _) s,t,a,by omega⟩

theorem greedyRows_spec (l : List ι) :
    S.greedyRows l ⊆ l.toFinset ∧ S.rowRank (S.greedyRows l) = S.rowRank l.toFinset ∧
      (S.greedyRows l).card = S.rowRank l.toFinset := by
  obtain ⟨_,t,a,b⟩ := S.greedyFrom_spec ∅ l
  rw [empty_union] at t a
  rw [rowRank_empty,card_empty,zero_add,add_zero,a] at b
  exact ⟨t,a,b⟩

theorem greedyRows_card_le (l : List ι) : (S.greedyRows l).card ≤ Fintype.card κ :=
  (S.greedyRows_spec l).2.2.le.trans (S.rowRank_le_width _)

theorem rowRank_difference (sub : U ⊆ V) :
    S.rowRank V ≤ S.rowRank U + (V \ U).card := by
  have e := S.rowRank_submod U (V \ U)
  rw [union_sdiff_of_subset sub] at e
  have := S.rowRank_le_card (V \ U)
  omega

theorem rowRank_independent_sub (sub : U ⊆ V) (ind : S.rowRank V = V.card) :
    S.rowRank U = U.card := by
  have a := S.rowRank_difference sub
  have b := card_sdiff_add_card_eq_card sub
  have := S.rowRank_le_card U
  omega

theorem greedyRows_independent (l : List ι) (sub : U ⊆ S.greedyRows l) :
    S.rowRank U = U.card := by
  obtain ⟨_,a,b⟩ := S.greedyRows_spec l
  exact S.rowRank_independent_sub sub (a.trans b.symm)

theorem greedyRows_step (l : List ι) (hi : i ∈ S.greedyRows l)
    (sub : U ⊆ S.greedyRows l) (fresh : i ∉ U) :
    S.rowRank (insert i U) = S.rowRank U + 1 := by
  rw [S.greedyRows_independent l (insert_subset hi sub),S.greedyRows_independent l sub,
    card_insert_of_not_mem fresh]

theorem greedyRows_full [Fintype ι] (l : List ι) (all : ∀ i, i ∈ l) :
    S.rowRank (S.greedyRows l) = S.pcRank ∧ (S.greedyRows l).card = S.pcRank := by
  have e : l.toFinset = univ := by
    ext i
    simp [all]
  obtain ⟨_,a,b⟩ := S.greedyRows_spec l
  rw [e,S.rowRank_univ] at a b
  exact ⟨a,b⟩

end System
end
end Rigidity.E3.PC
