import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordSpace
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


open Module
variable [DecidableEq ι] (S : System ι ι α) (k : Fin 3) (M : Point α d) (t : ℕ) (a : ι)
    (score : Finset (List α) → ℕ)

def System.Accurate : Prop :=
  ∀ W ⊆ shortWords α t,
    finrank ℚ (S.wordSpace k M t a W) = score W * Block.volume d

def prune (l : List (List α)) : Finset (List α) :=
  l.foldr (fun w U => if score U < score (insert w U) then insert w U else U) ∅

theorem System.prune_spec (acc : S.Accurate k M t a score) (l : List (List α))
    (sub : l.toFinset ⊆ shortWords α t) :
    let U := prune score l
    U ⊆ l.toFinset ∧ U.card ≤ score U ∧
    S.wordSpace k M t a l.toFinset ≤ S.wordSpace k M t a U := by
  induction l with
  | nil => simp [prune]
  | cons w l ih =>
    rw [List.toFinset_cons] at sub
    obtain ⟨hw,sl⟩ := insert_subset_iff.mp sub
    obtain ⟨su,card,le⟩ := ih sl
    let U := prune score l
    have big : S.wordSpace k M t a (insert w l.toFinset) ≤
        S.wordSpace k M t a (insert w U) := by
      apply S.space_le
      intro v hv u
      rcases mem_insert.mp hv with rfl|m
      · exact S.history_mem k M t a (mem_insert_self _ _) u
      exact S.wordSpace_mono k M t a (subset_insert w U) (le (S.history_mem k M t a m u))
    have sU : U ⊆ shortWords α t := su.trans sl
    rw [List.toFinset_cons,show prune score (w :: l) =
      (if score U < score (insert w U) then insert w U else U) from rfl]
    split
    next inc =>
      exact ⟨insert_subset_insert w su,(card_insert_le _ _).trans
        (le_trans (Nat.succ_le_succ card) inc),big⟩
    next low =>
      have eq := Submodule.eq_of_le_of_finrank_le (S.wordSpace_mono k M t a (subset_insert w U))
        (by rw [acc _ (insert_subset_iff.mpr ⟨hw,sU⟩),acc _ sU]
            exact Nat.mul_le_mul_right _ (not_lt.mp low))
      exact ⟨su.trans (subset_insert _ _),card,big.trans_eq eq.symm⟩

def frontier : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => prune score (extensions (frontier n)).toList

lemma extensions_sub {W : Finset (List α)} {n : ℕ} (h : W ⊆ shortWords α n) :
    extensions W ⊆ shortWords α (n+1) := by
  rw [shortWords]
  rintro (_|⟨i,w⟩) m
  · exact mem_insert_self _ _
  exact (extensions_cons i w).mpr (h ((extensions_cons i w).mp m))


theorem System.frontier_spec (acc : S.Accurate k M t a score) (n : ℕ) (hn : n ≤ t) :
    frontier score n ⊆ shortWords α n ∧
    (n ≠ 0 → (frontier score n).card ≤ score (frontier score n)) ∧
    S.wordSpace k M t a (shortWords α n) ≤ S.wordSpace k M t a (frontier score n) := by
  induction n with
  | zero => simp [frontier,shortWords]
  | succ n ih =>
    obtain ⟨sub,_,le⟩ := ih (by omega)
    have sub' := extensions_sub sub
    have lim : shortWords α (n+1) ⊆ shortWords α t := fun w hw =>
      (mem_shortWords w t).mpr (((mem_shortWords w _).mp hw).trans hn)
    have pr := S.prune_spec k M t a score acc (extensions (frontier score n)).toList
      (by rw [toList_toFinset]; exact sub'.trans lim)
    simp only [toList_toFinset] at pr
    rw [frontier]
    refine ⟨pr.1.trans sub',fun _ => pr.2.1,le_trans ?_ pr.2.2⟩
    apply S.space_le
    rintro (_|⟨i,w⟩) hw u
    · exact S.history_mem k M t a (mem_insert_self _ _) u
    rw [shortWords,extensions_cons] at hw
    exact S.cons_mem k M t a (le (S.history_mem k M t a hw u)) i


theorem System.frontier_hit (acc : S.Accurate k M t a score)
    {b : ι} {u v : Block.TensorIndex d} (nz : (S.eval M ^ t) (a,u) (b,v) ≠ 0) :
    ∃ w ∈ frontier score t, ∃ y z, S.word k M t w (a,y) (b,z) ≠ 0 := by
  obtain ⟨w,len,x,nonzero⟩ := S.word_of_power k M nz
  have m := (S.frontier_spec k M t a score acc t le_rfl).2.2
    (S.history_mem k M t a ((mem_shortWords w t).mpr len) u)
  by_contra! all
  apply nonzero
  change S.history k M t a w u ((Fin.last t,b),x) = 0
  generalize S.history k M t a w u = r at m ⊢
  induction m using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨⟨⟨w,hw⟩,y⟩,rfl⟩ := hr
    exact all w hw y x
  | zero => rfl
  | add f g _ _ hf hg => rw [Pi.add_apply,hf,hg,add_zero]
  | smul c f _ hf => rw [Pi.smul_apply,hf,smul_zero]

theorem System.frontier_bound (acc : S.Accurate k M t a score) (pos : 0 < Block.volume d)
    (n : ℕ) (hn : n ≤ t) :
    (frontier score n).card ≤ max 1 ((t+1) * Fintype.card ι) := by
  by_cases hn0 : n = 0
  · simp [hn0,frontier]
  obtain ⟨sub,c,_⟩ := S.frontier_spec k M t a score acc n hn
  have lim : shortWords α n ⊆ shortWords α t := fun w hw =>
    (mem_shortWords w t).mpr (((mem_shortWords w _).mp hw).trans hn)
  have bd := (S.historyRows k M t a (frontier score n)).rank_le_card_width
  rw [rank_eq_finrank_span_row,← System.wordSpace,acc _ (sub.trans lim),Fintype.card_prod,
    Fintype.card_prod,Fintype.card_fin] at bd
  exact (c hn0).trans ((Nat.le_of_mul_le_mul_right bd pos).trans (le_max_right _ _))

end Rigidity.E3.PC
