import Rigidity.Euclidean3.Complexity.Programs.PolyTable
import Rigidity.Euclidean3.Complexity.Programs.PolyProduct
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicParam

/-! Uniform bit computation for the rational interpolation candidate.
The two loops run over unary indices. A factor of one skips the excluded
index in the interpolation product. -/
open Finset
namespace Rigidity.E3.Poly
variable {α : Type} {d m : ℕ}

def paramEntry (N : Table) (d t f : ℕ) (z : ℚ) : Table :=
  fun i j => (if i < j then (t : ℚ) else 1) *
    ∑ a ∈ range d, N a ((a+j+d-i)%d) *
      ∏ b ∈ range d, if b = a then 1 else
        (z ^ i * (f : ℚ) - z ^ b) * invDiffNat d a b z

@[simp] theorem paramEntry_zero (N : Table) (t f : ℕ) (z : ℚ) (i j : ℕ) :
    paramEntry N 0 t f z i j = 0 := by simp [paramEntry]

lemma cyclic_val (a i j : Fin d) :
    (a + (j-i)).val = (a.val+j.val+d-i.val)%d := by
  rw [Fin.val_add, Fin.sub_def]
  change (a.val + (d - i.val + j.val) % d) % d = _
  rw [Nat.add_mod_mod]
  congr 1
  omega

theorem paramEntry_eq (N : Table) (L : α → Matrix (Fin d) (Fin d) ℚ)
    (x : Bool → ℕ) (z : ℚ) (l : α) (agree : ∀ a b : Fin d, N a.val b.val = L l a b)
    (i j : Fin d) :
    paramEntry N d (x true) (x false) z i.val j.val = PC.paramCandidate L x z l i j := by
  rw [paramEntry, PC.paramCandidate, Matrix.of_apply, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← cyclic_val, agree, Algebra.id.map_eq_id, RingHom.id_apply, ← Fin.prod_univ_eq_prod_range]
  congr 1
  rw [← prod_erase_mul univ _ (mem_univ a), if_pos rfl, mul_one]
  apply prod_congr rfl
  intro b hb
  rw [if_neg (fun h => (mem_erase.mp hb).1 (Fin.ext h)), invDiffNat_fin]

theorem paramEntry_fin (N : α → Matrix (Fin d) (Fin d) ℚ)
    (x : Bool → ℕ) (z : ℚ) (l : α) (i j : Fin d) :
    paramEntry (ofMatrix (N l)) d (x true) (x false) z i.val j.val =
      PC.paramCandidate N x z l i j :=
  paramEntry_eq _ _ _ _ _ (ofMatrix_apply _) _ _

namespace ComputesTable
variable {N : Args m → Table} {d t f i j : Args m → ℕ} {z : Args m → ℚ}

theorem paramEntry (hN : ComputesTable N) (hd : ComputesNat d) (ht : ComputesNat t)
    (hf : ComputesNat f) (hz : ComputesRat z) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => Poly.paramEntry (N x) (d x) (t x) (f x) (z x) (i x) (j x)) := by
  have lead : ComputesRat (fun x => if i x < j x then (t x : ℚ) else 1) := by
    apply (hi.ifLt hj ht.ratCast.bits (ComputesRat.const 1).bits).congr
    intro x
    simp only [apply_ite encodeRat]
  unfold Poly.paramEntry
  apply lead.mul
  apply hd.sumRange
  have ha := (proj (0 : Fin (m+1))).natLength
  have col := (((ha.add hj.weaken).add hd.weaken).sub hi.weaken).mod hd.weaken
  apply (hN.weaken.get ha col).mul
  apply hd.weaken.prodRange
  have hb := (proj (0 : Fin (m+2))).natLength
  have diff := ((hz.pow hi).mul hf.ratCast).weaken.weaken.sub (hz.weaken.weaken.pow hb)
  have weight := hz.weaken.weaken.invDiffNat hd.weaken.weaken ha.weaken hb
  apply (hb.ifEq ha.weaken (ComputesRat.const 1).bits (diff.mul weight).bits).congr
  intro x
  simp only [apply_ite encodeRat]

theorem paramTable (hN : ComputesTable N) (hd : ComputesNat d) (ht : ComputesNat t)
    (hf : ComputesNat f) (hz : ComputesRat z) :
    ComputesTable (fun x => Poly.paramEntry (N x) (d x) (t x) (f x) (z x)) :=
  hN.weaken.weaken.paramEntry hd.weaken.weaken ht.weaken.weaken hf.weaken.weaken
    hz.weaken.weaken (proj _).natLength (proj _).natLength

theorem paramEntryNat {w : Args m → ℕ} (hN : ComputesTable N) (hd : ComputesNat d)
    (ht : ComputesNat t) (hf : ComputesNat f) (hw : ComputesNat w)
    (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => Poly.paramEntry (N x) (d x) (t x) (f x) (w x : ℚ) (i x) (j x)) :=
  hN.paramEntry hd ht hf hw.ratCast hi hj

end ComputesTable

theorem toMatrix_paramEntry (N : α → Table) (x : Bool → ℕ) (z : ℚ) (l : α) :
    toMatrix d d (paramEntry (N l) d (x true) (x false) z) =
      PC.paramCandidate (fun a => toMatrix d d (N a)) x z l := by
  ext i j
  exact paramEntry_eq (N l) (fun a => toMatrix d d (N a)) x z l (fun _ _ => rfl) i j

end Rigidity.E3.Poly
