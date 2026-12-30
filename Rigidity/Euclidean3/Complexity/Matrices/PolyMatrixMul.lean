import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixBuild
import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixLength

/-! Exact rectangular matrix multiplication. The inner loop computes an
indexed sum of products. A compatible pair of input dimensions makes the
default zero outside each source rectangle immaterial. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def matMul (k : ℕ) (A B : Table) : Table :=
  fun i j => ∑ t ∈ Finset.range k, A i t * B t j

theorem matMul_trim {r k c i j : ℕ} (A B : Table) (hi : i < r) (hj : j < c) :
    matMul k (trim r k A) (trim k c B) i j = matMul k A B i j := by
  apply Finset.sum_congr rfl
  intro t ht
  simp [trim,hi,hj,Finset.mem_range.mp ht]

theorem matMul_height {k a b : ℕ} {A B : Table} {i j : ℕ}
    (ha : ∀ t, t < k → ratHeight (A i t) ≤ a)
    (hb : ∀ t, t < k → ratHeight (B t j) ≤ b) :
    ratHeight (matMul k A B i j) ≤ ratHeight 0 + k*(a+b+1) :=
  ratHeight_sum_range _ _ _ (fun t ht =>
    (ratHeight_mul _ _).trans (Nat.add_le_add (ha t ht) (hb t ht)))

theorem ComputesRat.sumNat {k : Args m → ℕ} (hk : ComputesNat k) (p : Args m → ℕ → ℚ)
    (h : ComputesRat (fun z : Args (m+1) => p (Fin.tail z) (z 0).length)) :
    ComputesRat (fun x => ∑ t ∈ Finset.range (k x), p x t) := by
  apply (h.sumRange hk).congr
  intro x
  simp only [Fin.tail_cons,Fin.cons_zero,unary_length]

variable {r k c i j : Args m → ℕ} {A B : Args m → Table} {u v : Args m → Word}

theorem Computes.dot (hu : Computes u) (hv : Computes v) (hk : ComputesNat k)
    (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => matMul (k x) (Poly.entry (u x)) (Poly.entry (v x)) (i x) (j x)) := by
  unfold matMul
  apply ComputesRat.sumNat hk
  exact (hu.weaken.entry hi.weaken (proj 0).natLength).mul
    (hv.weaken.entry (proj 0).natLength hj.weaken)

theorem ComputesMatrix.mul (ha : ComputesMatrix r k A) (hb : ComputesMatrix k c B) :
    ComputesMatrix r c (fun x => matMul (k x) (A x) (B x)) := by
  have h : ComputesMatrix r c (fun x => matMul (k x)
      (Poly.entry (encodeMatrix (r x) (k x) (A x)))
      (Poly.entry (encodeMatrix (k x) (c x) (B x)))) :=
    ofEntries ha.rows hb.cols (ha.bits.weaken.weaken.dot hb.bits.weaken.weaken
      ha.cols.weaken.weaken (proj _).natLength (proj _).natLength)
  apply h.congr
  intro x i hi j hj
  rw [entry_encode,entry_encode,matMul_trim _ _ hi hj]

def mulWords (u v : Word) : Word :=
  encodeMatrix (rows u) (cols v) (matMul (cols u) (entry u) (entry v))

theorem Computes.mulWords (hu : Computes u) (hv : Computes v) :
    Computes (fun x => Poly.mulWords (u x) (v x)) :=
  (ComputesMatrix.ofEntries (A := fun x => matMul (Poly.cols (u x))
    (Poly.entry (u x)) (Poly.entry (v x))) hu.rows hv.cols
      (hu.weaken.weaken.dot hv.weaken.weaken hu.cols.weaken.weaken
        (proj _).natLength (proj _).natLength)).bits

theorem mulWords_encode (r k c : ℕ) (A B : Table) :
    mulWords (encodeMatrix r k A) (encodeMatrix k c B) =
      encodeMatrix r c (matMul k A B) := by
  rw [mulWords,rows_encode,cols_encode,cols_encode,entry_encode,entry_encode]
  exact encodeMatrix_congr (fun _ hi _ hj => matMul_trim _ _ hi hj)

end Rigidity.E3.Poly
