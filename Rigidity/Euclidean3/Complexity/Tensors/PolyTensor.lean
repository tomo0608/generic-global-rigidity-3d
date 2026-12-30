import Rigidity.Euclidean3.Complexity.Tensors.PolyTensorTable

/-! Uniform polynomial-time computation of the rank of a three-factor
substitution from the dimensions and entry routines for the given data. -/
open Finset
namespace Rigidity.E3.Poly
variable {m : ℕ}
    {D E : Args m → TensorDims} {r c a i j : Args m → ℕ}
    {B : Args m → Table} {A M : Args m → Triple}

theorem ComputesDims.iteOn (hd : ComputesDims D) (he : ComputesDims E)
    (s : Finset (Fin 3)) {f g : Args m → ℚ} (hf : ComputesRat f) (hg : ComputesRat g) :
    ComputesRat (fun x => if ∀ k ∈ s, D x k = E x k then f x else g x) := by
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert k s _ ih =>
    apply ((hd k).iteRat (he k) ih hg).congr
    intro x
    simp only [forall_mem_insert]
    by_cases eq : D x k = E x k <;> simp [eq]

theorem computes_tensorSlot (k : Fin 3) (hd : ComputesDims D) (hb : ComputesTable B)
    (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => tensorSlot (D x) k (B x) (i x) (j x)) :=
  (hd.digit hi).iteOn (hd.digit hj) (univ.erase k)
    (hb.get (hd.digit hi k) (hd.digit hj k)) (.const 0)

theorem computes_tensor_entry (ha : ComputesNat a) (hd : ComputesDims D)
    (hb : ComputesTable B) (hA : ComputesTriple A) (hM : ComputesTriple M)
    (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => tensorTable (D x) (a x) (B x) (A x) (M x) (i x) (j x)) := by
  have term (k : Fin 3) : ComputesRat (fun x =>
      ∑ l ∈ range (a x), A x k l (i x / tensorSize (D x)) (j x / tensorSize (D x)) *
        tensorSlot (D x) k (M x k l) (i x % tensorSize (D x)) (j x % tensorSize (D x))) := by
    apply ComputesRat.sumNat ha
    exact (ComputesTable.get (hA k) (hi.div hd.size).weaken (hj.div hd.size).weaken).mul
      (computes_tensorSlot k hd.weaken (hM k) (hi.mod hd.size).weaken (hj.mod hd.size).weaken)
  simp only [tensorTable, Fin.sum_univ_three]
  exact ((hi.mod hd.size).iteRat (hj.mod hd.size) (hb.get (hi.div hd.size) (hj.div hd.size))
    (.const 0)).add (((term 0).add (term 1)).add (term 2))

theorem computes_tensor (ha : ComputesNat a) (hd : ComputesDims D)
    (hb : ComputesTable B) (hA : ComputesTriple A) (hM : ComputesTriple M) :
    ComputesTable (fun x => tensorTable (D x) (a x) (B x) (A x) (M x)) :=
  computes_tensor_entry ha.weaken.weaken hd.weaken.weaken hb.weaken.weaken
    hA.weaken.weaken hM.weaken.weaken (proj _).natLength (proj _).natLength

theorem computes_tensorScore (hr : ComputesNat r) (hc : ComputesNat c)
    (ha : ComputesNat a) (hd : ComputesDims D)
    (hb : ComputesTable B) (hA : ComputesTriple A) (hM : ComputesTriple M) :
    ComputesNat (fun x => tensorScore (r x) (c x) (a x) (D x) (B x) (A x) (M x)) :=
  ((computes_tensor ha hd hb hA hM).matrix (hr.mul hd.size) (hc.mul hd.size)).bits.elimRank.natLength

end Rigidity.E3.Poly
