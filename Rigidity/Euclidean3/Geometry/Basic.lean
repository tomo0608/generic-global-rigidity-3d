module

public import Rigidity.Rank

@[expose] public section

/-! Euclidean three-space. All reductions keep the original vertex labels.
Only pairs with both ends in the active set V are measured. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V B C X Y : Finset (Fin n)} {i j k : Fin n}

/-- A walk whose internal vertices belong to X. Equality is the empty walk. -/
inductive Via (G : Graph n) (X : Finset (Fin n)) : Fin n → Fin n → Prop
  | refl (i : Fin n) : Via G X i i
  | edge {i j : Fin n} : G.Adj i j → Via G X i j
  | join {i j k : Fin n} : k ∈ X → Via G X i k → Via G X k j → Via G X i j

lemma Via.symm (h : Via G X i j) : Via G X j i := by
  induction h with
  | refl i => exact .refl _
  | edge e => exact .edge e.symm
  | join hk _ _ a b => exact .join hk b a

lemma Via.mono (h : Via G X i j) (sub : X ⊆ Y) : Via G Y i j := by
  induction h with
  | refl i => exact .refl _
  | edge e => exact .edge e
  | join hk _ _ a b => exact .join (sub hk) a b

/-- Fill paths through X, leaving the endpoint restriction to the active set. -/
def fill (G : Graph n) (X : Finset (Fin n)) : Graph n where
  Adj i j := i ≠ j ∧ Via G X i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def torso (G : Graph n) (V B : Finset (Fin n)) : Graph n := fill G (V \ B)

def restrict (G : Graph n) (V : Finset (Fin n)) : Graph n where
  Adj i j := i ∈ V ∧ j ∈ V ∧ G.Adj i j
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

def Conn (G : Graph n) (V : Finset (Fin n)) (d : ℕ) : Prop :=
  d < V.card ∧ ∀ S ⊆ V, (#S < d) →
    ∀ i ∈ V \ S, ∀ j ∈ V \ S, Via G (V \ S) i j

def Clique (G : Graph n) (B : Finset (Fin n)) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, i ≠ j → G.Adj i j

def bipartite (G : Graph n) (V L : Finset (Fin n)) : Prop :=
  L ⊆ V ∧ ∀ i ∈ V, ∀ j ∈ V, G.Adj i j ↔ (i ∈ L ↔ j ∉ L)

def K55 (G : Graph n) (V : Finset (Fin n)) : Prop :=
  V.card = 10 ∧ ∃ L, bipartite G V L ∧ L.card = 5

def nbr (G : Graph n) (V : Finset (Fin n)) (v : Fin n) :=
  V.filter (G.Adj v)

def dropEdge (G : Graph n) (i j : Fin n) : Graph n := G.deleteEdges {s(i,j)}

/-- Maximum rank of half the squared-distance differential over real placements. -/
def rank (G : Graph n) (V : Finset (Fin n)) : ℕ :=
  sSup (Set.range fun p : Config n 3 => rowRank (restrict G V) 2 p)

def Rigid (G : Graph n) (V : Finset (Fin n)) : Prop :=
  3 ≤ V.card ∧ rank G V = 3 * V.card - 6

def RR (G : Graph n) (V : Finset (Fin n)) : Prop :=
  Rigid G V ∧ ∀ i ∈ V, ∀ j ∈ V, G.Adj i j → Rigid (dropEdge G i j) V

def freedom (G : Graph n) (V : Finset (Fin n)) (v : Fin n) : ℕ :=
  3 * (V.erase v).card - 6 - rank G (V.erase v)

/-- On a finite labelled set Euclidean congruence means equality of all pair distances.
Only p must be generic. q is an arbitrary real placement. -/
def GGR (G : Graph n) (V : Finset (Fin n)) : Prop :=
  ∀ p : Config n 3, AlgebraicGeneric p → ∀ q, Equivalent (restrict G V) 2 p q →
    ∀ i ∈ V, ∀ j ∈ V, measureP 2 (p i) (p j) = measureP 2 (q i) (q j)

lemma measure_sq (x y : Point 3) :
    measureP 2 x y = ∑ k, (x k - y k)^2 := by
  unfold measureP
  apply sum_congr rfl
  intro k _
  rw [Real.rpow_two, sq_abs]

lemma Clique.ggr (h : Clique G V) : GGR G V := by
  intro p _ q he a ha b hb
  by_cases e : a = b
  · subst b
    simp [measure_sq]
  exact he a b ⟨ha, hb, h a ha b hb e⟩

end Rigidity.E3
