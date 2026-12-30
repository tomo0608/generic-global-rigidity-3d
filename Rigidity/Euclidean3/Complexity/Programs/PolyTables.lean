import Rigidity.Euclidean3.Complexity.Programs.PolyBlowTable
import Rigidity.Euclidean3.Complexity.Programs.PolyTable
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


variable {B : Args m → Table} {A M : Args m → Tables}
  {f g r' c' d a : Args m → ℕ}

def ComputesTables (A : Args m → Tables) : Prop :=
  ComputesTable (fun z : Args (m+1) => A (Fin.tail z) (z 0).length)

theorem ComputesTable.comp {n : ℕ} {F : Args n → Table} {h : Args m → Args n}
    (hf : ComputesTable F) (hh : ∀ i, Computes (fun x => h x i)) :
    ComputesTable (fun x => F (h x)) := by
  let q (z : Args (m+2)) : Args (n+2) :=
    Fin.cons (z 0) (Fin.cons (z (Fin.succ 0)) (h (Fin.tail (Fin.tail z))))
  have good (i : Fin (n+2)) : Computes (fun z => q z i) := by
    cases i using Fin.cases with
    | zero => exact proj 0
    | succ i =>
      cases i using Fin.cases with
      | zero => exact proj (Fin.succ 0)
      | succ i => exact (hh i).weaken.weaken
  unfold ComputesTable at *
  apply (hf.comp (g := fun i x => q x i) good).congr
  intro z
  simp only [q,Fin.tail_cons,Fin.cons_zero,Fin.cons_succ]

theorem ComputesTables.atIndex (ha : ComputesTables A) (hf : ComputesNat f) :
    ComputesTable (fun x => A x (f x)) := by
  let h (x : Args m) : Args (m+1) := Fin.cons (unary (f x)) x
  have ok (i : Fin (m+1)) : Computes (fun x => h x i) := by
    cases i using Fin.cases with
    | zero => exact hf
    | succ j => exact proj j
  simpa only [h,Fin.tail_cons,Fin.cons_zero,unary_length] using
    ComputesTable.comp ha (h := h) ok

theorem ComputesTables.weaken (ha : ComputesTables A) :
    ComputesTables (fun z : Args (m+1) => A (Fin.tail z)) := by
  let h (z : Args (m+2)) : Args (m+1) := Fin.cons (z 0) (Fin.tail (Fin.tail z))
  have ok (i : Fin (m+1)) : Computes (fun x => h x i) := by
    cases i using Fin.cases with
    | zero => exact proj 0
    | succ j => exact proj j.succ.succ
  simpa only [ComputesTables,h,Fin.tail_cons,Fin.cons_zero] using
    ComputesTable.comp ha (h := h) ok

theorem ComputesNat.iteRat (hf : ComputesNat f) (hg : ComputesNat g)
    {p q : Args m → ℚ} (hp : ComputesRat p) (hq : ComputesRat q) :
    ComputesRat (fun x => if f x = g x then p x else q x) := by
  apply (hf.ifEq hg hp.bits hq.bits).congr
  intro x
  simp only [apply_ite encodeRat]

theorem computes_blow_entry (ha : ComputesNat a) (hd : ComputesNat d)
    (hb : ComputesTable B) (hc : ComputesTables A) (hm : ComputesTables M)
    (hi : ComputesNat f) (hj : ComputesNat g) :
    ComputesRat (fun x => blowTable (a x) (d x) (B x) (A x) (M x) (f x) (g x)) := by
  unfold blowTable
  apply ((hi.mod hd).iteRat (hj.mod hd) (hb.get (hi.div hd) (hj.div hd)) (.const 0)).add
  apply ComputesRat.sumNat ha
  exact (ComputesTable.get hc (hi.div hd).weaken (hj.div hd).weaken).mul
    (ComputesTable.get hm (hi.mod hd).weaken (hj.mod hd).weaken)

theorem computes_blow (ha : ComputesNat a) (hd : ComputesNat d)
    (hb : ComputesTable B) (hc : ComputesTables A) (hm : ComputesTables M) :
    ComputesTable (fun x => blowTable (a x) (d x) (B x) (A x) (M x)) :=
  computes_blow_entry ha.weaken.weaken hd.weaken.weaken hb.weaken.weaken hc.weaken.weaken
    hm.weaken.weaken (proj _).natLength (proj _).natLength

theorem computes_tableScore (hr : ComputesNat r') (hw : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesNat d)
    (hb : ComputesTable B) (hc : ComputesTables A) (hm : ComputesTables M) :
    ComputesNat (fun x => tableScore (r' x) (c' x) (a x) (d x) (B x) (A x) (M x)) :=
  ((computes_blow ha hd hb hc hm).matrix (hr.mul hd) (hw.mul hd)).bits.elimRank.natLength

end Rigidity.E3.Poly
