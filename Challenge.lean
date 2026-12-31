module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

@[expose] public section

/-!
# Generic global rigidity in three dimensions

Tomohiro Sugiyama, Hexagon 2612.12163v1, Theorems 1, 18, 19 and Section 10.
For a finite simple graph, every placement with algebraically independent
coordinates must be determined up to a Euclidean isometry by its edge lengths.
Only the initial placement must be generic. The exponent 2 gives squared
lengths. The dimension is 3. The two tests include completeness for n ≤ 4.

Read the final four statements first. The intervening definitions fix the
meaning of a torso, the rigidity matrix rank, and the value of a thin cover.
-/

noncomputable section
open Finset
open scoped Classical
namespace Rigidity

/-- A point with d real coordinates. -/
abbrev Point (d : ℕ) := Fin d → ℝ
/-- One point for each vertex label. -/
abbrev Config (n d : ℕ) := Fin n → Point d
/-- A simple undirected graph on n labels. -/
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

variable {n d : ℕ} {G : Graph n} {p : ℝ} {x y : Config n d}

/-- Sum of absolute coordinate differences raised to p. We only use p = 2. -/
def measureP (p : ℝ) (u v : Point d) := ∑ k, |u k - v k| ^ p

/-- The two placements have the same measurements on edges. -/
def Equivalent (G : Graph n) (p : ℝ) (x y : Config n d) : Prop :=
  ∀ i j, G.Adj i j → measureP p (x i) (x j) = measureP p (y i) (y j)

/-- An ambient bijection preserving all measurements takes x to y. -/
def Congruent (p : ℝ) (x y : Config n d) : Prop :=
  ∃ T : Point d ≃ Point d, (∀ a b, measureP p (T a) (T b) = measureP p a b) ∧
    ∀ i, T (x i) = y i

/-- Every real placement with the given edge measurements is congruent to x. -/
def Global (G : Graph n) (p : ℝ) (x : Config n d) : Prop :=
  ∀ y, Equivalent G p x y → Congruent p x y

/-- Index coordinates by vertex and coordinate number. -/
def flat (x : Config n d) (i : Fin n × Fin d) := x i.1 i.2

/-- All coordinates together are algebraically independent over the rationals. -/
def AlgebraicGeneric (x : Config n d) := AlgebraicIndependent ℚ (flat x)
/-- List each edge once, in increasing endpoint order. -/
abbrev Edge (G : Graph n) := {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

/-- Smaller endpoint. -/
def src (e : Edge G) := e.val.1
/-- Larger endpoint. -/
def dst (e : Edge G) := e.val.2
/-- One coordinate of one edge. -/
abbrev Slot (G : Graph n) (d : ℕ) := Edge G × Fin d

/-- Oriented coordinate difference. -/
def diff (x : Config n d) (i : Slot G d) := x (src i.1) i.2 - x (dst i.1) i.2
/-- Signed power of a coordinate difference. At p = 2 this is the difference itself. -/
def weights (G : Graph n) (p : ℝ) (x : Config n d) (i : Slot G d) : ℝ :=
  (if diff x i < 0 then -1 else 1) * |diff x i| ^ (p-1)
/-- Row applied to velocity u, with edge coefficients g. -/
def rate (g : Slot G d → ℝ) (u : Config n d) (e : Edge G) :=
  ∑ k : Fin d, g (e,k) * diff u (e,k)
/-- The rigidity operator preserves sums of velocities. -/
theorem rate_add (G : Graph n) (p : ℝ) (x : Config n d) :
    ∀ a b, rate (weights G p x) (a + b) = rate (weights G p x) a + rate (weights G p x) b := by
  intro a b
  funext e
  exact (Finset.sum_congr rfl fun k _ =>
    (congrArg (fun z => weights G p x (e,k) * z)
      (add_sub_add_comm (a (src e) k) (b (src e) k) (a (dst e) k) (b (dst e) k))).trans
      (mul_add _ _ _)).trans Finset.sum_add_distrib

/-- The rigidity operator commutes with real scaling. -/
theorem rate_smul (G : Graph n) (p : ℝ) (x : Config n d) :
    ∀ (c : ℝ) a, rate (weights G p x) (c • a) = c • rate (weights G p x) a := by
  intro c a
  funext e
  exact (Finset.sum_congr rfl fun k _ =>
    (congrArg (fun z => weights G p x (e,k) * z)
      (mul_sub c (a (src e) k) (a (dst e) k)).symm).trans
      (mul_left_comm _ _ _)).trans (Finset.mul_sum _ _ _).symm

/-- At p = 2 this is the rigidity matrix acting on velocities. -/
def rowMap (G : Graph n) (p : ℝ) (x : Config n d) :
    Config n d →ₗ[ℝ] (Edge G → ℝ) where
  toFun := rate (weights G p x)
  map_add' := rate_add G p x
  map_smul' := rate_smul G p x
/-- Dimension of the image of the row map. -/
def rowRank (G : Graph n) (p : ℝ) (x : Config n d) :=
  Module.finrank ℝ (LinearMap.range (rowMap G p x))

namespace E3
variable {V X : Finset (Fin n)} {i j : Fin n}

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

/-- Fill paths through X, leaving the endpoint restriction to the active set. -/
def fill (G : Graph n) (X : Finset (Fin n)) : Graph n where
  Adj i j := i ≠ j ∧ Via G X i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Join pairs in B via paths internal to V minus B. Only B is active in the rank test. -/
def torso (G : Graph n) (V B : Finset (Fin n)) : Graph n := fill G (V \ B)

/-- Retain exactly edges with both endpoints active. -/
def restrict (G : Graph n) (V : Finset (Fin n)) : Graph n where
  Adj i j := i ∈ V ∧ j ∈ V ∧ G.Adj i j
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

/-- More than d vertices and connectivity after deleting any set of fewer than d vertices. -/
def Conn (G : Graph n) (V : Finset (Fin n)) (d : ℕ) : Prop :=
  d < V.card ∧ ∀ S ⊆ V, (#S < d) →
    ∀ i ∈ V \ S, ∀ j ∈ V \ S, Via G (V \ S) i j

/-- Every two distinct vertices in B are adjacent. -/
def Clique (G : Graph n) (B : Finset (Fin n)) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, i ≠ j → G.Adj i j

/-- On V the edges are exactly the pairs across the partition L and V minus L. -/
def bipartite (G : Graph n) (V L : Finset (Fin n)) : Prop :=
  L ⊆ V ∧ ∀ i ∈ V, ∀ j ∈ V, G.Adj i j ↔ (i ∈ L ↔ j ∉ L)

/-- Complete bipartite with both sides of size five. -/
def K55 (G : Graph n) (V : Finset (Fin n)) : Prop :=
  V.card = 10 ∧ ∃ L, bipartite G V L ∧ L.card = 5

/-- Remove the unordered pair of endpoints. -/
def dropEdge (G : Graph n) (i j : Fin n) : Graph n := G.deleteEdges {s(i,j)}

/-- Maximum rank of half the squared-distance differential over real placements. -/
def rank (G : Graph n) (V : Finset (Fin n)) : ℕ :=
  sSup (Set.range fun p : Config n 3 => rowRank (restrict G V) 2 p)

/-- Full three-dimensional rank on at least three vertices. -/
def Rigid (G : Graph n) (V : Finset (Fin n)) : Prop :=
  3 ≤ V.card ∧ rank G V = 3 * V.card - 6

/-- Full rigidity before and after each single active edge deletion. -/
def RR (G : Graph n) (V : Finset (Fin n)) : Prop :=
  Rigid G V ∧ ∀ i ∈ V, ∀ j ∈ V, G.Adj i j → Rigid (dropEdge G i j) V

/-- Finite set of pairs, stored in increasing order by the tests below. -/
abbrev Pairs (n : ℕ) := Finset (Fin n × Fin n)
/-- Vertex sets listed in a proposed shelling order. -/
abbrev Blocks (n : ℕ) := List (Finset (Fin n))

/-- All unordered pairs in V, including nonedges. -/
def pairs (V : Finset (Fin n)) : Pairs n :=
  (V ×ˢ V).filter fun e => e.1 < e.2

/-- Pairs in V that are edges of G. -/
def edges (G : Graph n) (V : Finset (Fin n)) : Pairs n :=
  (pairs V).filter fun e => G.Adj e.1 e.2

/-- Union of the listed blocks. -/
def vertices (L : Blocks n) := L.toFinset.biUnion id
/-- Pairs lying together in at least one block. -/
def covered (L : Blocks n) : Pairs n := L.toFinset.biUnion pairs

/-- Blocks have size at least five. Pairwise overlap is at most thin, and overlap with all earlier blocks at most four. -/
structure Shell (V : Finset (Fin n)) (thin : ℕ) (L : Blocks n) : Prop where
  size : ∀ X ∈ L, X ⊆ V ∧ 5 ≤ X.card
  overlap : L.Pairwise (fun A B => (A ∩ B).card ≤ thin)
  order : ∀ A X B, L = A ++ X :: B → (X ∩ vertices A).card ≤ 4

/-- Number of blocks containing the pair. -/
def multiplicity (L : Blocks n) (e : Fin n × Fin n) :=
  (L.filter fun X => decide (e ∈ pairs X)).length

/-- Rank of a complete block of size at least five. -/
def capacity (X : Finset (Fin n)) : ℤ := 3 * (X.card : ℤ) - 6

/-- Sum of capacities less one for each repeated occurrence of any pair. Natural subtraction gives zero for absent pairs. -/
def value (V : Finset (Fin n)) (L : Blocks n) : ℤ :=
  (L.map capacity).sum - ∑ e ∈ pairs V, ((multiplicity L e - 1 : ℕ) : ℤ)

/-- F is a subset of edges. All other edges must be covered. -/
def Covers (G : Graph n) (V : Finset (Fin n)) (F : Pairs n) (L : Blocks n) : Prop :=
  F ⊆ edges G V ∧ edges G V \ F ⊆ covered L

/-- Test every admissible cover, including the empty list. Equality forces the single full block with no separate edges. -/
def CoverTest (G : Graph n) (V : Finset (Fin n)) : Prop :=
  ∀ (F : Pairs n) (L : Blocks n), Shell V 3 L → Covers G V F L →
    capacity V ≤ F.card + value V L ∧
    (F.card + value V L = capacity V → F = ∅ ∧ L = [V])

/-- Active neighbours of v. -/
def nbr (G : Graph n) (V : Finset (Fin n)) (v : Fin n) :=
  V.filter (G.Adj v)

namespace Queries
/-- Generic rigidity rank of the queried graph on all labels. -/
def oracle (G : Graph n) := rank G univ
namespace Fast
/-- A leaf or one finite batch of rank requests followed by a continuation. -/
inductive Plan (n : ℕ) where
  | done (b : Bool)
  | ask {I : Type} [Fintype I] (graphs : I → Graph n) (next : (I → ℕ) → Plan n)
/-- Follow the answers returned by r. -/
def Plan.run (r : Graph n → ℕ) : Plan n → Bool
  | .done b => b
  | @Plan.ask _ _I _inst g f => (f (r ∘ g)).run r
/-- Count every rank request along this path. -/
def Plan.calls (r : Graph n → ℕ) : Plan n → ℕ
  | .done _ => 0
  | @Plan.ask _ I _inst g f => Fintype.card I + (f (r ∘ g)).calls r
/-- Test the full rank after each specified edge deletion. -/
def checkEdges (G : Graph n) (V : Finset (Fin n)) (E : Pairs n) (next : Plan n) : Plan n :=
  .ask (fun e : ↥E => restrict (dropEdge G e.val.1 e.val.2) V) fun y =>
    if ∀ e, y e = 3 * V.card - 6 then next else .done false
/-- Retest the six neighbour pairs exactly when the eliminated vertex has degree four. -/
def after (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (t : Plan n) :=
  let W := nbr G V v
  if W.card = 4 then checkEdges (fill G {v}) (V.erase v) (pairs W) t else t
/-- Eligible vertices have at most one degree of freedom after deletion. -/
def choices (V : Finset (Fin n)) (y : Fin n → ℕ) :=
  V.filter fun v => 3 * (V.erase v).card - 6 - y v ≤ 1
/-- Ask a vertex deletion query at each label. -/
def tests (G : Graph n) (V : Finset (Fin n)) (v : Fin n) := restrict G (V.erase v)
/-- Check connectivity and the exception, then eliminate the least eligible vertex. -/
def loop : ℕ → Graph n → Finset (Fin n) → Plan n
  | 0, _, _ => .done false
  | k+1, G, V =>
    if Conn G V 4 ∧ ¬ K55 G V then
      if V.card = 5 then .done true else
      .ask (tests G V) fun y =>
        if h : (choices V y).Nonempty then
          let v := (choices V y).min' h
          after G V v (loop k (fill G {v}) (V.erase v))
        else .done false
    else .done false
/-- Check small graphs directly. Otherwise test rank and all edges before elimination. -/
def solve (G : Graph n) : Plan n :=
  if n ≤ 4 then .done (decide (Clique G univ)) else
  .ask (fun _ : Unit => restrict G univ) fun y =>
    if y () = 3*n-6 then checkEdges G univ (edges G univ) (loop n G univ)
    else .done false
end Fast
end Queries
end E3
end Rigidity

open Rigidity Rigidity.E3
namespace GlobalRigidity3D

/-- Theorem 1. Every surviving set of size at least five must give a redundantly rigid torso. -/
theorem torso {n : ℕ} (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      if n ≤ 4 then Clique G univ else
        Conn G univ 4 ∧ ¬ K55 G univ ∧
        ∀ B : Finset (Fin n), 5 ≤ B.card → RR (E3.torso G univ B) B :=
  by sorry

/-- Theorem 18. On 5-connected graphs redundant rigidity suffices except for K₅,₅. -/
theorem five_connected {n : ℕ} (G : Graph n) (h : Conn G univ 5) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      RR G univ ∧ ¬ K55 G univ :=
  by sorry

/-- Theorem 19. The exception is explicit here, so the test covers all graphs. -/
theorem cover {n : ℕ} (G : Graph n) :
    (∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ↔
      if n ≤ 4 then Clique G univ else ¬ K55 G univ ∧ CoverTest G univ :=
  by sorry

/-- Section 10. Correctness for the rank oracle and the query bound for every reply function. -/
theorem quadratic_queries {n : ℕ} (G : Graph n) :
    ((Queries.Fast.solve G).run Queries.oracle = true ↔
      ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p) ∧
    ∀ r, (Queries.Fast.solve G).calls r ≤ 1 + n*(n-1)/2 + n*(n+6) :=
  by sorry

end GlobalRigidity3D
