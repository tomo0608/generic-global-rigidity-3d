import Rigidity.Euclidean3.Complexity.Tensors.PolyTensorIndex

/-! The table of a tensor substitution, using only quotient, remainder
and comparison to recover the indices. Each coefficient table and block
is consulted at indices in its specified rectangle. -/

open Finset Matrix
namespace Rigidity.E3.Poly
variable {r c a : ℕ} {d : TensorDims} {B : Table} {A M : Triple}

def tensorSlot (d : TensorDims) (k : Fin 3) (U : Table) : Table :=
  fun i j => if ∀ t ∈ univ.erase k, tensorDigit d i t = tensorDigit d j t then
    U (tensorDigit d i k) (tensorDigit d j k) else 0

def tensorTable (d : TensorDims) (a : ℕ) (B : Table) (A M : Triple) : Table :=
  fun i j =>
    (if i % tensorSize d = j % tensorSize d then B (i / tensorSize d) (j / tensorSize d) else 0) +
    ∑ k, ∑ l ∈ range a, A k l (i / tensorSize d) (j / tensorSize d) *
      tensorSlot d k (M k l) (i % tensorSize d) (j % tensorSize d)

def tensorScore (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : ℕ :=
  List.length (elimRank (encodeMatrix (r * tensorSize d) (c * tensorSize d) (tensorTable d a B A M)))

theorem tensorSlot_eq (k : Fin 3) (U : Table) (V : Matrix (Fin (d k)) (Fin (d k)) ℚ)
    (h : ∀ i j : Fin (d k), U i j = V i j) (i j : Fin (tensorSize d)) :
    tensorSlot d k U i j = Block.embed (d := d) k V (tensorEquiv d i) (tensorEquiv d j) := by
  simp only [tensorSlot,tensorDigit_eq,Fin.val_inj,h,Block.embed,of_apply,
    mem_erase,mem_univ,and_true]

variable (S : PC.System (Fin r) (Fin c) (Fin a)) (M₀ : PC.Point (Fin a) d)
    (b : ∀ (i : Fin r) (j : Fin c), B i j = S.base i j)
    (hA : ∀ k (l : Fin a) (i : Fin r) (j : Fin c), A k l i j = S.coeff k l i j)
    (hM : ∀ k (l : Fin a) (i j : Fin (d k)), M k l i j = M₀ k l i j)
include b hA hM

theorem tensorTable_eq :
    toMatrix (r * tensorSize d) (c * tensorSize d) (tensorTable d a B A M) =
      (S.eval M₀).submatrix (tensorRows r d) (tensorRows c d) := by
  ext i j
  rw [toMatrix, of_apply, tensorTable, submatrix_apply, tensorRows_apply, tensorRows_apply,
    PC.System.eval, of_apply]
  change (if i.modNat.val = j.modNat.val then B i.divNat.val j.divNat.val else 0) +
    (∑ k, ∑ l ∈ range a, A k l i.divNat.val j.divNat.val *
      tensorSlot d k (M k l) i.modNat.val j.modNat.val) =
      (if tensorEquiv d i.modNat = tensorEquiv d j.modNat then S.base i.divNat j.divNat else 0) +
        ∑ k, ∑ l, S.coeff k l i.divNat j.divNat *
          Block.embed (d := d) k (M₀ k l) (tensorEquiv d i.modNat) (tensorEquiv d j.modNat)
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, b]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  rw [hA, tensorSlot_eq _ _ _ (hM k l)]

theorem tensorScore_eq :
    tensorScore r c a d B A M = (S.eval M₀).rank := by
  rw [tensorScore, elimRank_table, unary_length, tensorTable_eq S M₀ b hA hM, rank_submatrix]

end Rigidity.E3.Poly
