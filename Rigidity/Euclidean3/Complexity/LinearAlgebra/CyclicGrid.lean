import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicSearch
import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlowDescent

/-! Specialize the polynomial parameter to a small integer before
searching for a high rank. All search scores are rational ranks. -/
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace Rigidity.E3.PC
variable {K ι κ α : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype α] {d : ℕ}

def rootBlow (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ)
    (P : α → Matrix (Fin d) (Fin d) (MvPolynomial Unit ℚ)) :
    Matrix (ι × Fin d) (κ × Fin d) (MvPolynomial Unit ℚ) :=
  .of fun a b => C (if a.2 = b.2 then B a.1 b.1 else 0) +
    ∑ l, C (A l a.1 b.1) * P l a.2 b.2

variable (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ)
  (P : α → Matrix (Fin d) (Fin d) (MvPolynomial Unit ℚ))

omit [Fintype ι] [Fintype κ] in
lemma rootBlow_degree {D : ℕ} (deg : ∀ l i j, (P l i j).totalDegree ≤ D)
    (a : ι × Fin d) (b : κ × Fin d) :
    (rootBlow B A P a b).totalDegree ≤ D := by
  unfold rootBlow
  rw [Matrix.of_apply]
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
  intro l _
  exact (totalDegree_mul _ _).trans (by simpa using deg l a.2 b.2)


theorem rootBlow_grid (ζ : K) {D : ℕ} (deg : ∀ l i j, (P l i j).totalDegree ≤ D) :
    ∃ z : ℕ, z ≤ D * (Fintype.card κ * d) ∧
      (blow (B.map (algebraMap ℚ K)) (fun i => (A i).map (algebraMap ℚ K))
        (fun i => (P i).map (aeval fun _ => ζ))).rank ≤
      (blow B A (fun i => (P i).map (eval fun _ => (z : ℚ)))).rank := by
  obtain ⟨x,b,le⟩ := rank_grid_le (rootBlow B A P) (fun _ => ζ) D (rootBlow_degree B A P deg)
  have eq : x = fun _ => x () := by funext i; cases i; rfl
  rw [eq] at le
  refine ⟨x (),by simpa using b (),?_⟩
  have a : (rootBlow B A P).map (aeval fun _ => ζ) =
      blow (B.map (algebraMap ℚ K)) (fun i => (A i).map (algebraMap ℚ K))
        (fun i => (P i).map (aeval fun _ => ζ)) := by
    ext i j
    by_cases h : i.2 = j.2 <;> simp [rootBlow,blow,h]
  have c : (rootBlow B A P).map (eval fun _ => (x () : ℚ)) =
      blow B A (fun i => (P i).map (eval fun _ => (x () : ℚ))) := by
    ext i j
    simp [rootBlow,blow]
  rwa [a,c] at le


/-- A two-coordinate search at each value of the third coordinate.
The first and second cutoffs need not coincide. -/
def search3 (score : (Bool → ℕ) → ℕ → ℕ) (m n : ℕ) : (Bool → ℕ) × ℕ :=
  let y := fun z => twoSearch (fun x => score x z) m
  let z := (bestThrough (fun z => score (y z) z) n).1
  (y z,z)

theorem search3_max (score : (Bool → ℕ) → ℕ → ℕ) (m n : ℕ)
    (x : Bool → ℕ) (z : ℕ) (bx : ∀ i, x i ≤ m) (bz : z ≤ n) :
    score x z ≤ score (search3 score m n).1 (search3 score m n).2 := by
  let y := fun z => twoSearch (fun t => score t z) m
  obtain ⟨_,eq,best⟩ := bestThrough_spec (fun z => score (y z) z) n
  exact (twoSearch_max (fun t => score t z) m x bx).trans ((best z bz).trans_eq eq)

theorem search3_bound (score : (Bool → ℕ) → ℕ → ℕ) (m n : ℕ) :
    (∀ i, (search3 score m n).1 i ≤ m) ∧ (search3 score m n).2 ≤ n :=
  by
    unfold search3
    dsimp only
    exact ⟨fun i => twoSearch_bound _ _ i,(bestThrough_spec _ _).1⟩

end Rigidity.E3.PC
