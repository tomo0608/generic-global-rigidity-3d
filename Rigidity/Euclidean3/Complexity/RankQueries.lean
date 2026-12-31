module

public import Rigidity.Euclidean3.Elimination.SmallGlobal
public import Rigidity.Euclidean3.Stress.StressNecessity
public import Rigidity.Euclidean3.Stress.K55
public import Rigidity.Euclidean3.Stress.Hendrickson

@[expose] public section

/-! Section 10. A deterministic decision tree over the ordinary rank
oracle on graphs with n labels. Each nonterminal round asks for one rank,
the single-edge deletions, and the single-vertex deletions. The chosen
vertex is the least eligible one. Only rank queries are counted here. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Queries
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)}

abbrev Request (n : ℕ) := Unit ⊕ (Fin n × Fin n) ⊕ Fin n

def batch (G : Graph n) (V : Finset (Fin n)) : Request n → Graph n
  | .inl _ => restrict G V
  | .inr (.inl (i,j)) => restrict (dropEdge G i j) V
  | .inr (.inr i) => restrict G (V.erase i)

def oracle (G : Graph n) := rank G univ

lemma oracle_restrict (G : Graph n) (V : Finset (Fin n)) :
    oracle (restrict G V) = rank G V := by
  have e : restrict (restrict G V) univ = restrict G V := by ext; simp [restrict]
  unfold oracle rank
  rw [e]

def Accepted (G : Graph n) (V : Finset (Fin n)) (y : Request n → ℕ) :=
  Conn G V 4 ∧ ¬ K55 G V ∧ y (.inl ()) = 3 * V.card - 6 ∧
    ∀ i ∈ V, ∀ j ∈ V, G.Adj i j → y (.inr (.inl (i,j))) = 3 * V.card - 6

def eligible (V : Finset (Fin n)) (y : Request n → ℕ) :=
  V.filter fun v => 3 * (V.erase v).card - 6 - y (.inr (.inr v)) ≤ 1

lemma accepted_iff (size : 5 ≤ V.card) :
    Accepted G V (oracle ∘ batch G V) ↔ Conn G V 4 ∧ ¬ K55 G V ∧ RR G V := by
  simp [Accepted,batch,oracle_restrict,RR,Rigid,show 3 ≤ V.card by omega]

lemma eligible_iff (i) :
    i ∈ eligible V (oracle ∘ batch G V) ↔ i ∈ V ∧ freedom G V i ≤ 1 := by
  simp [eligible,batch,oracle_restrict,freedom]

inductive Tree (n : ℕ) where
  | done (answer : Bool)
  | ask (graphs : Request n → Graph n) (next : (Request n → ℕ) → Tree n)

def solve : ℕ → Graph n → Finset (Fin n) → Tree n
  | 0, _, _ => .done false
  | k+1, G, V =>
    if V.card ≤ 4 then .done (decide (Clique G V))
    else .ask (batch G V) fun y =>
      if Accepted G V y then
        if V.card = 5 then .done true else
        if h : (eligible V y).Nonempty then
          let v := (eligible V y).min' h
          solve k (fill G {v}) (V.erase v)
        else .done false
      else .done false

def Tree.run (r : Graph n → ℕ) : Tree n → Bool
  | .done a => a
  | .ask graphs next => (next (r ∘ graphs)).run r

def Tree.calls (r : Graph n → ℕ) : Tree n → ℕ
  | .done _ => 0
  | .ask graphs next => Fintype.card (Request n) + (next (r ∘ graphs)).calls r

lemma bound (r : Graph n → ℕ) (k : ℕ) (G : Graph n) (V : Finset (Fin n)) :
    (solve k G V).calls r ≤ k * (1 + (n*n+n)) := by
  induction k generalizing G V with
  | zero => simp [solve,Tree.calls]
  | succ k ih =>
    rw [solve,Nat.succ_mul,add_comm]
    split
    · exact Nat.zero_le _
    rw [Tree.calls,show Fintype.card (Request n) = 1 + (n*n+n) by simp [Request]]
    apply Nat.add_le_add_left
    split_ifs <;> first | apply ih | exact Nat.zero_le _

theorem correct (peel : Statement.elimination) (k : ℕ) (fuel : V.card < k) :
    (solve k G V).run oracle = true ↔ GGR G V := by
  induction k generalizing G V with
  | zero => omega
  | succ k ih =>
    rw [solve]
    split
    · rename_i h
      simpa only [Tree.run,decide_eq_true_eq] using (small_global (G := G) h).symm
    rename_i large
    have size : 5 ≤ V.card := by omega
    rw [Tree.run]
    split
    · rename_i ok
      obtain ⟨hc,hb,hr⟩ := (accepted_iff size).mp ok
      split
      · rename_i five
        exact iff_of_true rfl (hc.five_clique five).ggr
      split
      · rename_i m
        let v := (eligible V (oracle ∘ batch G V)).min' m
        obtain ⟨hv,le⟩ := (eligible_iff (G := G) (V := V) v).mp (min'_mem _ m)
        have sub : (V.erase v).card < k := by rw [card_erase_of_mem hv]; omega
        rw [peel G V v ⟨hv,hc,hr,le⟩,and_iff_right hb]
        exact ih sub
      rename_i none
      obtain ⟨v,hv,_,_,le⟩ := exists_step freedomSum hc hr
      exact (none ⟨v,(eligible_iff _).mpr ⟨hv,le⟩⟩).elim
    rename_i fail
    refine iff_of_false (by simp [Tree.run]) fun hg => fail ((accepted_iff size).mpr ?_)
    have c : Source.cgt210 := cgt_of_necessity GHT.necessity
    exact ⟨hg.connected size,fun t => k55 G V t hg,(hendrickson c (ghtRank_of_cgt c) G V size hg).2⟩


theorem reduction (peel : Statement.elimination) (G : Graph n) :
    ∃ t : Tree n, (t.run oracle = true ↔ GGR G univ) ∧
      ∀ r, t.calls r ≤ (n+1) * (1 + (n*n+n)) :=
  ⟨solve (n+1) G univ,correct peel _ (by simp),fun r => bound r _ _ _⟩

end Rigidity.E3.Queries
