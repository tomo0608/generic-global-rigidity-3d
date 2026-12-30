import Rigidity.Euclidean3.Complexity.Programs.PolySearchBest

/-! The false coordinate is the inner search. At each fixed true
coordinate, compute the winning false coordinate and maximum score.
Then search the row maxima and retrieve the chosen row's inner index. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

namespace ComputesNat
variable {n : Args m → ℕ}

theorem pairAt (score : Args m → (Bool → ℕ) → ℕ)
    (h : ComputesNat (fun z : Args (m+2) => score (Fin.tail (Fin.tail z))
      (fun b => if b then (z (Fin.succ 0)).length else (z 0).length)))
    {a : Args m → Bool → ℕ} (ha : ∀ b, ComputesNat (fun x => a x b)) :
    ComputesNat (fun x => score x (a x)) := by
  let row := fun z : Args (m+1) => fun j : ℕ =>
    score (Fin.tail z) (fun b => if b then (z 0).length else j)
  have h' := h.atIndex (p := row) (ha false).weaken
  have e : ComputesNat (fun z : Args (m+1) =>
      score (Fin.tail z) (fun b => if b then (z 0).length else a (Fin.tail z) false)) := h'
  apply (e.cons (ha true) (x := fun x => x) (fun i => proj i)).congr
  intro x
  simp only [Fin.tail_cons,Fin.cons_zero,unary_length]
  congr 1
  funext b
  cases b <;> rfl

theorem twoSearch (hn : ComputesNat n) (score : Args m → (Bool → ℕ) → ℕ)
    (h : ComputesNat (fun z : Args (m+2) => score (Fin.tail (Fin.tail z))
      (fun b => if b then (z (Fin.succ 0)).length else (z 0).length))) (b : Bool) :
    ComputesNat (fun x => PC.twoSearch (score x) (n x) b) := by
  let inner := fun (z : Args (m+1)) (j : ℕ) =>
    score (Fin.tail z) (fun b => if b then (z 0).length else j)
  let row := fun x (i : ℕ) =>
    PC.bestThrough (fun j => score x (fun b => if b then i else j)) (n x)
  have rowMax := hn.weaken.bestThroughScore inner h
  have rowIdx := hn.weaken.bestThrough inner h
  have hi := hn.bestThrough (fun x i => (row x i).2) rowMax
  cases b
  · exact rowIdx.atIndex (p := fun x i => (row x i).1) hi
  exact hi

theorem twoSearchScore (hn : ComputesNat n) (score : Args m → (Bool → ℕ) → ℕ)
    (h : ComputesNat (fun z : Args (m+2) => score (Fin.tail (Fin.tail z))
      (fun b => if b then (z (Fin.succ 0)).length else (z 0).length))) :
    ComputesNat (fun x => score x (PC.twoSearch (score x) (n x))) :=
  pairAt score h (a := fun x => PC.twoSearch (score x) (n x)) (hn.twoSearch score h)

end ComputesNat

end Rigidity.E3.Poly
