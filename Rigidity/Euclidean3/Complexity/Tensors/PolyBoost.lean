import Rigidity.Euclidean3.Complexity.Pencils.PolyReduceSeries
import Rigidity.Euclidean3.Complexity.Programs.PolyStateCode
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


variable {r' c' a n : Args m → ℕ} {D : Args m → TensorDims}
    {B : Args m → Table} {A M : Args m → Triple}

theorem computes_reduceSeries (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesDims D) (hb : ComputesTable B)
    (hA : ComputesTriple A) (hM : ComputesTriple M) (hn : ComputesNat n) :
    ComputesTriple (fun x => reduceSeries (r' x) (c' x) (a x) (D x) (B x) (A x) (M x) (n x)) := by
  let F := fun x => reduceSeries (r' x) (c' x) (a x) (D x) (B x) (A x) (M x)
  let step := fun z : Args (m+2) =>
    let x := Fin.tail (Fin.tail z)
    let e := (stepSizes (r' x + c' x))^[(z 0).length+1] (D x)
    roundTriple (r' x) (c' x) (a x) e (B x) (A x)
      (cutTriple (a x) (D x) (decodeTriple (D x) (z (Fin.succ 0))))
  have he := hd.weaken.weaken.iterStepSizes (hr.add hc).weaken.weaken
    ((proj 0).natLength.add (.const 1))
  have hs : ComputesTriple step := computes_roundTriple hr.weaken.weaken hc.weaken.weaken
    ha.weaken.weaken he hb.weaken.weaken hA.weaken.weaken
    (((proj (Fin.succ 0)).decodeTriple hd.weaken.weaken).cut ha.weaken.weaken hd.weaken.weaken)
  have init : ComputesTriple (fun x => F x 0) := computes_roundTriple hr hc ha hd hb hA hM
  obtain ⟨p,hp⟩ := (hc.mul hd.size).bits.length
  simp only [unary_length] at hp
  suffices ComputesTriple (fun x => cutTriple (a x) (D x) (F x (unary (n x)).length)) by
    simpa only [F,unary_length,reduceSeries_cut] using this
  refine ComputesTriple.recIndex ha hd hn.bits F step init hs (p+1) ?_ ?_
  · intro x t _ k l _ i _ j _
    rw [eval_add,eval_one]
    exact ((reduceSeries_bound _ _ _ _ _ _ _ t).height k l i j).trans
      (Nat.succ_le_succ ((Nat.mul_le_mul_left _ (tensorSize_mono (iter_stepSizes_le _ _ _))).trans (hp x)))
  intro x t _ k l _ i _ j _
  simp only [step,Fin.tail_cons,Fin.cons_succ,Fin.cons_zero,unary_length,cut_decodeTriple_encode]
  exact (congrArg (fun f : Triple => f k l i j) (reduceSeries.eq_2 _ _ _ _ _ _ _ t)).symm

/-- The input is a strict gain over level s. The output is a bounded
integer witness at the next level. -/
def boostState (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) (s : ℕ) : State :=
  let e := PC.shape d s
  ⟨s+1,(stepSizes (r+c))^[tensorSize e] e,
    reduceSeries r c a e B A (padTriple d e M) (tensorSize e)⟩

theorem computes_boostState (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesDims D) (hb : ComputesTable B)
    (hA : ComputesTriple A) (hM : ComputesTriple M) (hn : ComputesNat n) :
    ComputesState (fun x => boostState (r' x) (c' x) (a x) (D x) (B x) (A x) (M x) (n x)) := by
  have he := hd.shape hn
  exact ⟨hn.add (.const 1),he.iterStepSizes (hr.add hc) he.size,
    computes_reduceSeries hr hc ha he hb hA (computes_padTriple hd he hM) he.size⟩


structure ValidState (r c a : ℕ) (B : Table) (A : Triple) (x : State) : Prop where
  good : GoodTriple r c a x.level x.dims B A x.data
  small : ∀ k, x.dims k ≤ PC.gapBound (r+c)
  bound : SmallTriple (c * tensorSize x.dims) x.data
  cut : cutState a x = x

theorem reduceSeries_current (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) (t : ℕ) :
    cutTriple a ((stepSizes (r+c))^[t] d) (reduceSeries r c a d B A M t) =
      reduceSeries r c a d B A M t := by
  cases t <;> rw [reduceSeries] <;> exact roundTriple_cut _ _ _ _ _

theorem boostState_spec {a s : ℕ} {d : TensorDims} {B : Table} {A M : Triple}
    (h : s * tensorSize d < tensorScore r c a d B A M) :
    ValidState r c a B A (boostState r c a d B A M s) := by
  have gain := padTriple_score _ _ _ _ _ _ _ _ h
  have pos := PC.shape_pos d s
  have cop := PC.shape_coprime d s
  let e := PC.shape d s
  refine ⟨reduceSeries_good pos cop gain (tensorSize e), reduceSeries_small pos cop gain,
    reduceSeries_bound _ _ _ _ _ _ _ _,?_⟩
  exact State.ext rfl rfl (reduceSeries_current r c a e B A (padTriple d e M) (tensorSize e))

end Rigidity.E3.Poly
