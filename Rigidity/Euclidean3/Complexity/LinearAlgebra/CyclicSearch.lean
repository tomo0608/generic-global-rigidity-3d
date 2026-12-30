import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicDeform
import Rigidity.Euclidean3.LocalRigidity.RankDescent
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {K ι κ : Type} [Field K] {d : ℕ} [NeZero d]

/-- Exhaustive search in two dimensions, with a cached optimum on each row. -/
def twoSearch (score : (Bool → ℕ) → ℕ) (m : ℕ) : Bool → ℕ :=
  let row := fun i => bestThrough (fun j => score fun b => if b then i else j) m
  let i := (bestThrough (fun a => (row a).2) m).1
  fun b => if b then i else (row i).1

lemma twoSearch_bound (score : (Bool → ℕ) → ℕ) (m : ℕ) (b : Bool) :
    twoSearch score m b ≤ m := by
  unfold twoSearch
  dsimp only
  split <;> exact (bestThrough_spec _ _).1

lemma twoSearch_max (score : (Bool → ℕ) → ℕ) (m : ℕ) (x : Bool → ℕ)
    (h : ∀ i, x i ≤ m) : score x ≤ score (twoSearch score m) := by
  let row := fun i => bestThrough (fun j => score fun b => if b then i else j) m
  have p := (bestThrough_spec (fun a => (row a).2) m).2
  have hi := p.2 (x true) (h true)
  rw [p.1] at hi
  let i := (bestThrough (fun a => (row a).2) m).1
  have lo : score x ≤ (row (x true)).2 := by
    have l := (bestThrough_spec (fun j => score fun b => if b then x true else j) m).2.2
      (x false) (h false)
    rwa [show (fun b : Bool => if b then x true else x false) = x by funext b; cases b <;> rfl] at l
  have eq : (row i).2 = score (twoSearch score m) :=
    (bestThrough_spec (fun j => score fun b => if b then i else j) m).2.1
  exact lo.trans (hi.trans eq.le)

variable {α : Type} [Fintype α] [Fintype ι] [Fintype κ] [CharZero K]
  (B : Matrix ι κ K) (A : α → Matrix ι κ K) (N : α → Matrix (Fin d) (Fin d) K)

def select (ζ : K) : α → Matrix (Fin d) (Fin d) K :=
  candidate ζ N (twoSearch (fun y => (blow B A (candidate ζ N y)).rank)
    (d * (Fintype.card κ * d)))

theorem select_spec {ζ : K} [NeZero ζ] (hz : IsPrimitiveRoot ζ d) :
    (blow B A N).rank ≤ (blow B A (select B A N ζ)).rank ∧
    d ∣ (blow B A (select B A N ζ)).rank := by
  let P := fun l => curve ζ (N l)
  let score := fun y => (blow B A (candidate ζ N y)).rank
  let m := d * (Fintype.card κ * d)
  let y := twoSearch score m
  obtain ⟨x,hx,best,div⟩ := round_grid B A P hz (fun l => curve_degree _ _) (fun l => curve_twist _ hz)
  have p := best (fun _ => 1)
  have q := best (fun i => (y i : K))
  simp only [deform_eval,P,curve_one _ hz] at p q div
  have eq : score x = score y := (twoSearch_max score m x hx).antisymm q
  change (blow B A N).rank ≤ score y ∧ d ∣ score y
  rw [← eq]
  exact ⟨p,div⟩

end Rigidity.E3.PC
