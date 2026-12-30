import Rigidity.Euclidean3.Complexity.Programs.PolySearchTwo

/-! Uniform three-dimensional search. Inputs to the score routine are
the false coordinate, true coordinate and final parameter in unary,
followed by the original tuple. All tie decisions are those of
`PC.bestThrough`, including a constant score and zero search cutoffs. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

namespace ComputesNat
variable {n d : Args m → ℕ}

theorem search3 (hn : ComputesNat n) (hd : ComputesNat d)
    (score : Args m → (Bool → ℕ) → ℕ → ℕ)
    (h : ComputesNat (fun z : Args (m+3) => score (Fin.tail (Fin.tail (Fin.tail z)))
      (fun b => if b then (z (Fin.succ 0)).length else (z 0).length)
      (z (Fin.succ (Fin.succ 0))).length)) :
    (∀ b, ComputesNat (fun x => (PC.search3 (score x) (n x) (d x)).1 b)) ∧
    ComputesNat (fun x => (PC.search3 (score x) (n x) (d x)).2) := by
  let slice := fun (z : Args (m+1)) a => score (Fin.tail z) a (z 0).length
  let y := fun x k => PC.twoSearch (fun a => score x a k) (n x)
  have hs := hn.weaken.twoSearchScore slice h
  have hk := hd.bestThrough (fun x k => score x (y x k) k) hs
  refine ⟨fun b => ?_,hk⟩
  exact (hn.weaken.twoSearch slice h b).atIndex (p := fun x k => y x k b) hk

theorem tripleAt (score : Args m → (Bool → ℕ) → ℕ → ℕ)
    (h : ComputesNat (fun z : Args (m+3) => score (Fin.tail (Fin.tail (Fin.tail z)))
      (fun b => if b then (z (Fin.succ 0)).length else (z 0).length)
      (z (Fin.succ (Fin.succ 0))).length))
    {a : Args m → Bool → ℕ} {k : Args m → ℕ}
    (ha : ∀ b, ComputesNat (fun x => a x b)) (hk : ComputesNat k) :
    ComputesNat (fun x => score x (a x) (k x)) := by
  let slice := fun (z : Args (m+1)) t => score (Fin.tail z) t (z 0).length
  have hp := pairAt slice h (a := fun z => a (Fin.tail z)) (fun b => (ha b).weaken)
  exact hp.atIndex (p := fun x i => score x (a x) i) hk

theorem search3Score (hn : ComputesNat n) (hd : ComputesNat d)
    (score : Args m → (Bool → ℕ) → ℕ → ℕ)
    (h : ComputesNat (fun z : Args (m+3) => score (Fin.tail (Fin.tail (Fin.tail z)))
      (fun b => if b then (z (Fin.succ 0)).length else (z 0).length)
      (z (Fin.succ (Fin.succ 0))).length)) :
    ComputesNat (fun x => score x (PC.search3 (score x) (n x) (d x)).1
      (PC.search3 (score x) (n x) (d x)).2) := by
  obtain ⟨ha,hk⟩ := hn.search3 hd score h
  exact tripleAt score h (a := fun x => (PC.search3 (score x) (n x) (d x)).1) ha hk

end ComputesNat

end Rigidity.E3.Poly
