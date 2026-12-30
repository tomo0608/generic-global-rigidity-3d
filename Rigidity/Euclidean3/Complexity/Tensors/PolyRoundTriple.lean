import Rigidity.Euclidean3.Complexity.Pencils.PolyRankPass
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


variable {r' c' a : Args m → ℕ} {D : Args m → TensorDims}
    {B : Args m → Table} {A M N : Args m → Triple}

theorem ComputesNat.iteTriple {f g : Args m → ℕ} (hf : ComputesNat f) (hg : ComputesNat g)
    (hM : ComputesTriple M) (hN : ComputesTriple N) :
    ComputesTriple (fun x => if f x = g x then M x else N x) := by
  intro k
  simp only [ite_apply]
  unfold ComputesTables ComputesTable
  simp only [ite_apply]
  exact hf.weaken.weaken.weaken.iteRat hg.weaken.weaken.weaken (hM k) (hN k)

theorem computes_rankPass (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesDims D) (hb : ComputesTable B)
    (hA : ComputesTriple A) (hM : ComputesTriple M) :
    ComputesTriple (fun x => rankPass (r' x) (c' x) (a x) (D x) (B x) (A x) (M x)) := by
  have h := hM.cut ha hd
  have q := computes_axisPass hr hc ha hd hb hA h
  exact ((computes_tensorScore hr hc ha hd hb hA h).iteTriple
    (computes_tensorScore hr hc ha hd hb hA q) h q).cut ha hd

theorem SmallTriple.height {M : Triple} {w : ℕ} (h : SmallTriple w M) (k l i j) :
    ratHeight (M k l i j) ≤ w + 1 := by
  obtain ⟨z,b,e⟩ := h k l i j
  rw [e]
  exact (ratHeight_cast_le z).trans (Nat.succ_le_succ b)

theorem computes_roundTriple (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesDims D) (hb : ComputesTable B)
    (hA : ComputesTriple A) (hM : ComputesTriple M) :
    ComputesTriple (fun x => roundTriple (r' x) (c' x) (a x) (D x) (B x) (A x) (M x)) := by
  let F := fun x n => (rankPass (r' x) (c' x) (a x) (D x) (B x) (A x))^[n]
    (firstPass (r' x) (c' x) (a x) (D x) (B x) (A x) (M x))
  let step := fun z : Args (m+2) =>
    let x := Fin.tail (Fin.tail z)
    rankPass (r' x) (c' x) (a x) (D x) (B x) (A x) (decodeTriple (D x) (z (Fin.succ 0)))
  have hs : ComputesTriple step := computes_rankPass hr.weaken.weaken hc.weaken.weaken
    ha.weaken.weaken hd.weaken.weaken hb.weaken.weaken hA.weaken.weaken
    ((proj (Fin.succ 0)).decodeTriple hd.weaken.weaken)
  have init : ComputesTriple (fun x => F x 0) :=
    (computes_axisPass hr hc ha hd hb hA hM).cut ha hd
  have hw := hc.mul hd.size
  obtain ⟨p,hp⟩ := hw.bits.length
  simp only [unary_length] at hp
  have eq (x) (n) : cutTriple (a x) (D x) (F x n) = F x n :=
    (iterPass_data _ _ _ _ _ _ _ n).1
  suffices ComputesTriple (fun x => cutTriple (a x) (D x)
      (F x (unary (c' x * tensorSize (D x))).length)) by
    simpa only [unary_length,eq] using this
  refine ComputesTriple.recIndex ha hd hw.bits F step init hs (p+1) ?_ ?_
  · intro x n _ k l _ i _ j _
    rw [eval_add,eval_one]
    exact ((iterPass_data _ _ _ _ _ _ _ n).2.height k l i j).trans (Nat.succ_le_succ (hp x))
  intro x n _ k l _ i _ j _
  simp only [F,step,Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,Function.iterate_succ_apply']
  simp only [rankPass,cut_decodeTriple_encode]

end Rigidity.E3.Poly
