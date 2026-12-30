import Rigidity.Euclidean3.Complexity.Matrices.PolyInverseTrace

/-! Compile the augmented elimination using the unary order as its
iteration counter. The bound works for singular inputs as well. -/
open Polynomial
namespace Rigidity.E3.Poly
namespace Inverse
open PC.Elimination
variable {m n : ℕ}

lemma branchLt {i j : Args m → ℕ} {f g : Args m → ℚ}
    (hi : ComputesNat i) (hj : ComputesNat j) (hf : ComputesRat f) (hg : ComputesRat g) :
    ComputesRat (fun x => if i x < j x then f x else g x) := by
  apply (hi.ifLt hj hf.bits hg.bits).congr
  intro x
  simp only [apply_ite encodeRat]

variable {u : Args m → Word} {d : Args m → ℕ} {A : Args m → Table}

theorem computes_augment (hd : ComputesNat d) (hA : ComputesTable A) :
    ComputesTable (fun x => augment (d x) (A x)) := by
  have i := (proj (Fin.succ (0 : Fin (m+1)))).natLength
  have j := (proj (0 : Fin (m+2))).natLength
  have q := hd.weaken.weaken
  exact branchLt i q
    (branchLt j q (hA.weaken.weaken.get i j) ((q.add i).iteRat j (.const 1) (.const 0)))
    (branchLt j q (i.iteRat (q.add j) (.const 1) (.const 0)) (.const 0))

theorem computes_step (hd : ComputesNat d) (hu : Computes u) :
    Computes (fun x => step (d x) (u x)) := by
  have v := (hu.table.matrix hd hd).bits
  exact (v.entry v.pivotRow v.pivotCol).ifZero hu (hu.pivotAt v.pivotRow v.pivotCol)

def work (n : ℕ) (A : Table) : Word := (step n)^[n] (start n A)

theorem computes_work (hd : ComputesNat d) (hA : ComputesTable A) :
    Computes (fun x => work (d x) (A x)) := by
  have hstart : Computes (fun x => start (d x) (A x)) :=
    ((computes_augment hd hA).matrix (hd.add hd) (hd.add hd)).bits
  obtain ⟨p,hp⟩ := hstart.length
  have count : Computes (fun x => unary (d x)) := hd
  have loop := hstart.iterate count (computes_step hd.weaken (proj 0)) (elimBound.comp p)
  simp only [Fin.tail_cons,Fin.cons_zero,unary_length] at loop
  apply loop
  intro x i _
  rw [eval_comp]
  apply le_trans _ (mono elimBound (hp x))
  rw [start_eq]
  exact length_le _ _

end Inverse

variable {m : ℕ}

def inverseTable (n : ℕ) (A : Table) : Table :=
  fun i j => -entry (Inverse.work n A) (n+i) (n+j)

theorem computes_inverseTable {n : Args m → ℕ} {A : Args m → Table}
    (hn : ComputesNat n) (hA : ComputesTable A) :
    ComputesTable (fun x => inverseTable (n x) (A x)) :=
  ((Inverse.computes_work hn hA).weaken.weaken.entry
    (hn.weaken.weaken.add (proj _).natLength)
    (hn.weaken.weaken.add (proj _).natLength)).neg

end Rigidity.E3.Poly
