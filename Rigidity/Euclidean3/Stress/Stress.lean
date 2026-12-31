module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Rigidity.Euclidean3.Geometry.Anchors
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! Stress criteria cited in §§5, 7, 8 and 11, specialized to dimension three.
Stress matrices are extended by zero on the inactive labels. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 3}

abbrev StressMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

structure Stress (G : Graph n) (V : Finset (Fin n)) (p : Config n 3)
    (M : StressMatrix n) : Prop where
  symm : M.IsSymm
  support : ∀ i j, M i j ≠ 0 → i ∈ V ∧ j ∈ V ∧ (i = j ∨ G.Adj i j)
  constant : M *ᵥ (fun _ => 1) = 0
  coordinate : ∀ k, M *ᵥ (fun i => p i k) = 0

def MaxStress (G : Graph n) (V : Finset (Fin n)) (p : Config n 3) : Prop :=
  ∃ M, Stress G V p M ∧ M.rank = V.card - 4

def AffineValues (V : Finset (Fin n)) (p : Config n 3) (x : Fin n → ℝ) : Prop :=
  ∃ (c : ℝ) (u : Point 3), ∀ i ∈ V, x i = c + p i ⬝ᵥ u

def SharedKernel (G : Graph n) (V : Finset (Fin n)) (p : Config n 3) (x : Fin n → ℝ) : Prop :=
  ∀ M, Stress G V p M → M *ᵥ x = 0

def NoConic (G : Graph n) (V : Finset (Fin n)) (p : Config n 3) : Prop :=
  ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm →
    (∀ i ∈ V, ∀ j ∈ V, G.Adj i j → (p i - p j) ⬝ᵥ Q *ᵥ (p i - p j) = 0) → Q = 0

def FullSpan (V : Finset (Fin n)) (p : Config n 3) : Prop :=
  ∀ (u : Point 3) (c : ℝ), (∀ i ∈ V, p i ⬝ᵥ u = c) → u = 0

def SuperStable (G : Graph n) (V : Finset (Fin n)) (p : Config n 3) : Prop :=
  FullSpan V p ∧ NoConic G V p ∧
    ∃ M, Stress G V p M ∧ M.PosSemidef ∧ M.rank = V.card - 4

namespace Source

/-- Survey, Theorem 2.5, Hendrickson's necessary conditions. -/
def hendrickson : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → GGR G V → Conn G V 4 ∧ RR G V

/-- Connelly–Gortler–Theran, Theorem 2.10, the open-set conclusion used here. -/
def cgt210 : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → GGR G V →
    ∃ U : Set (Config n 3), IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U,
      rowRank (restrict G V) 2 p = 3 * V.card - 6 ∧ SuperStable G V p

/-- Gortler–Healy–Thurston, Theorems 1.13–1.14, with a generic placement fixed. -/
def ghtRank : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → ∀ p, AlgebraicGeneric p →
    (GGR G V ↔ MaxStress G V p)

/-- GHT Theorem 4.4. Inactive coordinates are free on both sides. -/
def ght44 : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → ∀ p, AlgebraicGeneric p →
    (GGR G V ↔ ∀ x, SharedKernel G V p x → AffineValues V p x)

/-- GHT §3.4, the bipartite exception. -/
def k55 : Prop := ∀ {n} (G : Graph n) (V : Finset (Fin n)), K55 G V → ¬ GGR G V

end Source

theorem generic_psd (existence : Source.cgt210) (size : 5 ≤ V.card) (hg : GGR G V) :
    ∃ p : Config n 3, AlgebraicGeneric p ∧ ∃ M, Stress G V p M ∧ M.PosSemidef ∧
      M.rank = V.card - 4 := by
  obtain ⟨U,ho,ne,h⟩ := existence G V size hg
  obtain ⟨p,hp,mem⟩ := (Four.dense_algebraic n 3).exists_mem_open ho ne
  exact ⟨p,hp,(h p mem).2.2.2⟩

theorem common_witness (kernel : Source.ght44) (size : 5 ≤ V.card)
    (hp : AlgebraicGeneric p) (hg : ¬ GGR G V) :
    ∃ x, SharedKernel G V p x ∧ ¬ AffineValues V p x := by
  by_contra! bad
  exact hg ((kernel G V size p hp).mpr bad)

theorem necessity_of_sources (h : Source.hendrickson) (k : Source.k55) : Necessity := by
  intro n G V size hg
  exact ⟨(h G V size hg).1,(h G V size hg).2,fun he => k G V he hg⟩

end Rigidity.E3
