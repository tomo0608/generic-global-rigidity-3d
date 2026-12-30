import Rigidity.Euclidean3.Complexity.PartialCommutation.PCBounded
import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank

/-! Bounded integer witnesses for the partially commutative rank.
Every scalar entry of a substitution is a separate variable, so each
entry of the expanded matrix has total degree at most one. -/
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} {d : Fin 3 → ℕ}

/-- One variable for each scalar entry of the three matrix families. -/
abbrev Entry (α : Type) (d : Fin 3 → ℕ) :=
  Σ k : Fin 3, α × Fin (d k) × Fin (d k)

def pointEntries (M : Point α d) (x : Entry α d) : ℚ :=
  M x.1 x.2.1 x.2.2.1 x.2.2.2

def entryPoint (x : Entry α d → ℚ) : Point α d :=
  fun k i => Matrix.of fun a b => x ⟨k,i,a,b⟩

@[simp] lemma entryPoint_entries (M : Point α d) : entryPoint (pointEntries M) = M := rfl

def integerPoint (x : Entry α d → ℕ) : Point α d :=
  entryPoint (fun i => (x i : ℚ))

def BoundedEntries (N : Point α d) (B : ℕ) : Prop :=
  ∀ k i a b, ∃ t : ℕ, t ≤ B ∧ N k i a b = (t : ℚ)

variable [Fintype α] (S : System ι κ α)

/-- The expanded system before specialization of the entry variables. -/
def System.symbolic (d : Fin 3 → ℕ) :
    Matrix (ι × Block.TensorIndex d) (κ × Block.TensorIndex d) (MvPolynomial (Entry α d) ℚ) :=
  Matrix.of fun a b =>
    C (if a.2 = b.2 then S.base a.1 b.1 else 0) +
    ∑ k, ∑ i, C (S.coeff k i a.1 b.1) *
      (if ∀ l, l ≠ k → a.2 l = b.2 l then X ⟨k,i,a.2 k,b.2 k⟩ else 0)

lemma System.symbolic_degree (d : Fin 3 → ℕ) (a b) :
    (S.symbolic d a b).totalDegree ≤ 1 := by
  rw [System.symbolic,Matrix.of_apply]
  apply (totalDegree_add _ _).trans
  refine max_le (by rw [totalDegree_C]; decide) ?_
  apply totalDegree_finsetSum_le
  intro k _
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  split <;> simp

lemma System.symbolic_eval (x : Entry α d → ℚ) :
    (S.symbolic d).map (MvPolynomial.eval x) = S.eval (entryPoint x) := by
  ext a b
  simp only [System.symbolic,Matrix.map_apply,Matrix.of_apply,map_add,eval_C,map_sum,map_mul,
    apply_ite (MvPolynomial.eval x),eval_X,map_zero,System.eval,Block.embed,entryPoint]

lemma System.symbolic_aeval (M : Point α d) :
    (S.symbolic d).map (aeval (pointEntries M)) = S.eval M := by
  have eq : (⇑(aeval (R := ℚ) (pointEntries M))) = ⇑(MvPolynomial.eval (pointEntries M)) := by
    exact congrArg DFunLike.coe (coe_aeval_eq_eval (pointEntries M))
  rw [eq,S.symbolic_eval,entryPoint_entries]

variable [Fintype ι] [Fintype κ]

/-- No loss in rank when restricting the entries to the integer grid from
zero through the number of columns of the expanded matrix. -/
theorem System.integer_grid (M : Point α d) :
    ∃ x : Entry α d → ℕ, (∀ i, x i ≤ Fintype.card κ * Block.volume d) ∧
      (S.eval M).rank ≤ (S.eval (integerPoint x)).rank := by
  obtain ⟨x,b,le⟩ := rank_grid_le (S.symbolic d) (pointEntries M) 1 (S.symbolic_degree d)
  rw [S.symbolic_aeval,S.symbolic_eval] at le
  exact ⟨x,fun i => by simpa only [one_mul,Fintype.card_prod,Block.volume] using b i,le⟩

theorem System.integer_point (M : Point α d) :
    ∃ N : Point α d, BoundedEntries N (Fintype.card κ * Block.volume d) ∧
      (S.eval M).rank ≤ (S.eval N).rank := by
  obtain ⟨x,b,le⟩ := S.integer_grid M
  exact ⟨integerPoint x,fun k i a c => ⟨_,b ⟨k,i,a,c⟩,rfl⟩,le⟩

/-- A witness of the true partially commutative rank, retaining the small
pairwise coprime dimensions and using only bounded integer entries. -/
theorem pcRank_integer :
    ∃ x : Input α, Good S S.pcRank x ∧ Small (Fintype.card ι + Fintype.card κ) x ∧
      (S.eval x.data).rank = S.pcRank * Block.volume x.sizes ∧
      BoundedEntries x.data (Fintype.card κ * Block.volume x.sizes) := by
  obtain ⟨x,g,m,_⟩ := pcRank_attained S
  obtain ⟨N,b,le⟩ := S.integer_point x.data
  have high := g.high.trans le
  have up := (S.pcRank_le (r := S.pcRank)).mp le_rfl x.sizes N
  exact ⟨⟨x.sizes,N⟩,⟨g.pos,g.cop,high⟩,m,le_antisymm up high,b⟩

section Bounds
variable {s : ℕ} {x : Input α}

omit [Fintype α] in
theorem Small.volume_le (h : Small s x) :
    Block.volume x.sizes ≤ (gapBound s)^3 := by
  rw [Block.volume_eq]
  calc
    _ ≤ ∏ _k : Fin 3, gapBound s := prod_le_prod (fun _ _ => Nat.zero_le _) (fun k _ => h k)
    _ = _ := by simp

theorem Small.entryCount (h : Small s x) :
    Fintype.card (Entry α x.sizes) ≤ 3 * Fintype.card α * (gapBound s)^2 := by
  simp only [Entry,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ ∑ _k : Fin 3, Fintype.card α * (gapBound s * gapBound s) :=
      sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul (h k) (h k)))
    _ = _ := by simp [pow_two,mul_assoc]

end Bounds

/-- Explicit polynomial bounds for the number of scalar entries and the
largest integer used, in terms of the dimensions of the original system. -/
theorem pcRank_polynomial_witness :
    let s := Fintype.card ι + Fintype.card κ
    ∃ x : Input α, Good S S.pcRank x ∧ Small s x ∧
      (S.eval x.data).rank = S.pcRank * Block.volume x.sizes ∧
      Fintype.card (Entry α x.sizes) ≤ 3 * Fintype.card α * (gapBound s)^2 ∧
      BoundedEntries x.data (Fintype.card κ * (gapBound s)^3) := by
  obtain ⟨x,g,m,eq,b⟩ := pcRank_integer S
  refine ⟨x,g,m,eq,m.entryCount,fun k i a c => ?_⟩
  obtain ⟨v,le,h⟩ := b k i a c
  exact ⟨v,le.trans (Nat.mul_le_mul_left _ m.volume_le),h⟩

end Rigidity.E3.PC
