import Rigidity.Euclidean3.Complexity.Pencils.PolyRankStates
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open Function
variable {r' c' a : Args m → ℕ} {B : Args m → Table} {A : Args m → Triple}
    {F G : Args m → State} {find : Args m → State → State}

theorem computes_zeroState : ComputesState (fun _ : Args m => zeroState) :=
  ⟨.const 0,fun _ => .const 1,fun _ => ComputesRat.const 0⟩

theorem computes_checkedGain (hr : ComputesNat r') (hc : ComputesNat c') (ha : ComputesNat a)
    (hb : ComputesTable B) (hA : ComputesTriple A) (hf : ComputesState F) (hg : ComputesState G) :
    ComputesState (fun x => checkedGain (r' x) (c' x) (a x) (B x) (A x) (F x) (G x)) :=
  (hf.level.mul hg.dims.size).ltState (computes_tensorScore hr hc ha hg.dims hb hA hg.data)
    (computes_boostState hr hc ha hg.dims hb hA hg.data hf.level) hf

/-- A uniform time bound for the full improvement loop. Even a routine
offering incorrect candidates cannot make the stored states too large. -/
theorem computes_rankStates (hr : ComputesNat r') (hc : ComputesNat c') (ha : ComputesNat a)
    (hb : ComputesTable B) (hA : ComputesTriple A)
    (hfind : ∀ {X : Args (m+2) → State}, ComputesState X →
      ComputesState (fun z => find (Fin.tail (Fin.tail z)) (X z))) :
    ComputesState (fun x => rankStates (r' x) (c' x) (a x) (B x) (A x) (find x) (c' x)) := by
  let run := fun x => rankStates (r' x) (c' x) (a x) (B x) (A x) (find x)
  let read := fun z : Args (m+2) => cutState (a (Fin.tail (Fin.tail z))) (decodeState (z (Fin.succ 0)))
  let step := fun z : Args (m+2) =>
    let x := Fin.tail (Fin.tail z)
    checkedGain (r' x) (c' x) (a x) (B x) (A x) (read z) (find x (read z))
  have hread : ComputesState read := (proj (Fin.succ 0)).decodeState.cut ha.weaken.weaken
  have hs : ComputesState step := computes_checkedGain hr.weaken.weaken hc.weaken.weaken
    ha.weaken.weaken hb.weaken.weaken hA.weaken.weaken hread (hfind hread)

  have hd : ComputesDims (fun x _ => PC.gapBound (r' x + c' x)) :=
    fun _ => (hr.add hc).gapBound
  obtain ⟨p,hp⟩ := ((hc.add (hd 0)).add ((hc.mul hd.size).add (.const 1))).length
  have v (x) (n) : ValidState (r' x) (c' x) (a x) (B x) (A x) (run x n) := rankStates_valid n
  have cut (x) (n) : cutState (a x) (run x n) = run x n := (v x n).cut
  suffices ComputesState (fun x => cutState (a x) (run x (unary (c' x)).length)) by
    simpa only [unary_length,cut] using this
  refine ComputesState.recIndex ha hc.bits run step computes_zeroState hs p ?_ ?_
  · intro x n _
    have b := hp x
    dsimp only at b
    have l := (v x n).level_le.trans (system_width ..)
    refine ⟨by omega,fun k => ((v x n).small k).trans (by omega),?_⟩
    intro k u _ i _ j _
    have t := tensorSize_mono (d := fun _ => PC.gapBound (r' x + c' x)) (v x n).small
    exact ((v x n).bound.height k u i j).trans
      ((Nat.succ_le_succ (Nat.mul_le_mul_left (c' x) t)).trans (Nat.le_trans (Nat.le_add_left _ _) b))
  intro x n _
  simp only [step,read,Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,cut_decodeState_encode,cut]
  exact (congrArg (cutState (a x)) (rankStates_succ (r := r' x) (c := c' x) (a := a x) (B := B x) (A := A x) (find := find x) n).symm).trans (cut x (n+1))

end Rigidity.E3.Poly
