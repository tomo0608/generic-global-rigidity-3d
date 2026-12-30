import Rigidity.Euclidean3.Complexity.Programs.PolyWords

/-! A bounded right fold on little-endian words. Each step sees one bit,
the accumulator, and the original input tuple. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def low (u : Word) : Bool := u.head?.getD false

lemma byBit {u : Args m → Word} (hu : Computes u) (p : Bool → Args m → Word)
    (h : ∀ b, Computes (p b)) : Computes (fun x => p (low (u x)) x) := by
  apply (hu.branch (h false) (h false) (h true)).congr
  intro x
  cases u x with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem foldR {u : Args m → Word} (hu : Computes u)
    (F : Args m → Word → Word) (step : Bool → Args (m+1) → Word)
    (init : Computes (fun x => F x [])) (hs : ∀ b, Computes (step b))
    (bound : Polynomial ℕ)
    (small : ∀ x (v : Word), v.length ≤ (u x).length → (F x v).length ≤ bound.eval (size x))
    (next : ∀ x b v, step b (Fin.cons (F x v) x) = F x (b :: v)) :
    Computes (fun x => F x (u x)) := by
  let acc := fun x i => F x ((u x).drop ((u x).length - i))
  have hi : Computes (fun x => acc x 0) := init.congr (by simp [acc])
  have len (x) (i) (_ : i ≤ (u x).length) : (acc x i).length ≤ bound.eval (size x) :=
    small x _ (by simp)
  have hstep := byBit (hu.reverse.weaken.weaken.drop (proj 0))
    (fun b z => step b (Fin.tail z)) (fun b => (hs b).weaken)
  suffices Computes (fun x => acc x (u x).length) from this.congr (by simp [acc])
  refine hu.recIndex acc hi hstep bound len ?_
  intro x i il
  simp only [Fin.tail_cons,Fin.cons_zero,List.length_replicate,next]
  unfold acc
  rw [next]
  congr 1
  have lt : (u x).length - (i+1) < (u x).length := by omega
  have ir : i < (u x).reverse.length := by simpa
  rw [List.drop_eq_getElem_cons lt,low,List.head?_drop,List.getElem?_eq_getElem ir,
    List.getElem_reverse]
  simp only [Option.getD_some]
  simp only [show (u x).length - 1 - i = (u x).length - (i+1) by omega,
    show (u x).length - (i+1) + 1 = (u x).length - i by omega]

end Binary
end Rigidity.E3.Poly
