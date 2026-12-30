import Rigidity.Euclidean3.Complexity.Programs.PolyRange

/-! Tests on binary words. The comparison scans all positions that can be
occupied in either input and collects one witness per differing position. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
open Machine
variable {K : Type} {m n : ℕ}
variable {f g y z : Args m → Word}

theorem Computes.ifEmpty (hf : Computes f) (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if f x = [] then y x else z x) := by
  apply (hf.branch hy hz hz).congr
  intro x
  cases f x with
  | nil => rfl
  | cons b xs => cases b <;> rfl

theorem Computes.ifHeadEq (hf : Computes f) (hg : Computes g)
    (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if (f x).head? = (g x).head? then y x else z x) := by
  apply (hf.branch (hg.branch hy hz hz) (hg.branch hz hy hz) (hg.branch hz hz hy)).congr
  intro x
  cases f x with
  | nil =>
    cases g x with
    | nil => rfl
    | cons b v => cases b <;> rfl
  | cons a u =>
    cases g x with
    | nil => cases a <;> rfl
    | cons b v => cases a <;> cases b <;> rfl

lemma mismatch_nil (u v : Word) :
    ((List.range (u ++ v).length).flatMap
      (fun i => if (u.drop i).head? = (v.drop i).head? then [] else [false])) = [] ↔ u = v := by
  simp only [List.flatMap_eq_nil_iff,List.mem_range,List.length_append,List.head?_drop]
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < u.length + v.length
    · by_contra ne
      simpa [ne] using h i hi
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  rintro rfl i _
  simp

theorem Computes.ifEq (hf : Computes f) (hg : Computes g) (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if f x = g x then y x else z x) := by
  have mismatch := (hf.weaken.drop (proj 0)).ifHeadEq (hg.weaken.drop (proj 0))
    (const []) (const [false])
  apply (((hf.append hg).flatMapRange mismatch).ifEmpty hy hz).congr
  intro x
  simp only [Fin.tail_cons,Fin.cons_zero,List.length_replicate,mismatch_nil]

theorem Computes.eqBit (hf : Computes f) (hg : Computes g) :
    Computes (fun x => [decide (f x = g x)]) := by
  apply (hf.ifEq hg (const [true]) (const [false])).congr
  intro x
  by_cases h : f x = g x <;> simp [h]

end Rigidity.E3.Poly
