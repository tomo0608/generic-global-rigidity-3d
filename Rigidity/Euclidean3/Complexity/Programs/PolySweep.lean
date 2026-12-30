import Rigidity.Euclidean3.Complexity.Programs.PolyCoordMove
import Rigidity.Euclidean3.Complexity.Programs.PolyStack
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


variable {B : Args m → Table} {A N : Args m → Tables}
  {r' c' d a n : Args m → ℕ}

theorem ComputesTables.put {v : Args m → ℚ} (hN : ComputesTables N) (hd : ComputesNat d)
    (hn : ComputesNat n) (hv : ComputesRat v) :
    ComputesTables (fun x => Poly.put (d x) (N x) (n x) (v x)) := by
  let p := hd.weaken.weaken.weaken
  let j := (proj (0 : Fin (m+3))).natLength
  let i := (proj (Fin.succ (0 : Fin (m+2)))).natLength
  let l := (proj (Fin.succ (Fin.succ (0 : Fin (m+1))))).natLength
  exact ((j.add (p.mul i)).add ((p.mul p).mul l)).iteRat hn.weaken.weaken.weaken
    hv.weaken.weaken.weaken hN

theorem computes_moveTables (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesNat d)
    (hb : ComputesTable B) (hA : ComputesTables A) (hN : ComputesTables N) (hn : ComputesNat n) :
    ComputesTables (fun x => moveTables (r' x) (c' x) (a x) (d x) (B x) (A x) (N x) (n x)) := by
  apply hN.put hd hn
  apply ComputesNat.ratCast
  apply (hc.mul hd).bestThrough
  exact computes_tableScore hr.weaken hc.weaken ha.weaken hd.weaken hb.weaken hA.weaken
    (hN.weaken.put hd.weaken hn.weaken (proj 0).natLength.ratCast)

theorem sweepTables_height {a d : ℕ} {B : Table} {A N : Tables} (n l i j : ℕ) :
    ratHeight (sweepTables r c a d B A N n l i j) ≤ ratHeight (N l i j) + c*d + 1 := by
  rcases sweepTables_value (r := r) (c := c) (a := a) (d := d)
    (B := B) (A := A) (N := N) n l i j with ⟨_,e⟩|⟨z,hz,e⟩
  · rw [e]; omega
  rw [e]
  exact (ratHeight_cast_le z).trans (by omega)


theorem computes_sweepTables (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesNat d)
    (hb : ComputesTable B) (hA : ComputesTables A) (hN : ComputesTables N) (hn : ComputesNat n) :
    ComputesTables (fun x => cutTables (a x) (d x) (d x)
      (sweepTables (r' x) (c' x) (a x) (d x) (B x) (A x) (N x) (n x))) := by
  let F := fun x => sweepTables (r' x) (c' x) (a x) (d x) (B x) (A x) (N x)
  let step := fun z : Args (m+2) =>
    let x := Fin.tail (Fin.tail z)
    moveTables (r' x) (c' x) (a x) (d x) (B x) (A x)
      (unstack (d x) (entry (z (Fin.succ 0)))) (z 0).length
  have hs : ComputesTables step := computes_moveTables hr.weaken.weaken hc.weaken.weaken
    ha.weaken.weaken hd.weaken.weaken hb.weaken.weaken hA.weaken.weaken
    ((proj (Fin.succ 0)).table.unstack hd.weaken.weaken) (proj 0).natLength
  obtain ⟨p,hp⟩ := hN.height ha hd hd
  obtain ⟨q,hq⟩ := Computes.length (hc.mul hd)
  suffices ComputesTables (fun x => cutTables (a x) (d x) (d x)
      (F x (unary (n x)).length)) by simpa only [unary_length] using this
  refine ComputesTables.recIndex ha hd hd hn F step hN hs (p+q+1) ?_ ?_
  · intro x t _ l hl i hi j hj
    have h := hq x
    rw [unary_length] at h
    simp only [eval_add,eval_one]
    exact (sweepTables_height t l i j).trans
      (Nat.add_le_add_right (Nat.add_le_add (hp x l hl i hi j hj) h) _)
  intro x t _ l hl i hi j hj
  simp only [step,Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,unary_length]
  exact moveTables_congr t (fun s u v => unstack_entry_encode (F x t)
    s.isLt u.isLt v.isLt) ⟨l,hl⟩ ⟨i,hi⟩ ⟨j,hj⟩

end Rigidity.E3.Poly
