import Rigidity.Euclidean3.Complexity.Pencils.PolyRank
import Rigidity.Euclidean3.Complexity.Arithmetic.PolyUnaryOps
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open Matrix Finset
abbrev Tables := ℕ → Table

def blowTable (a d : ℕ) (B : Table) (A M : Tables) : Table :=
  fun i j => (if i % d = j % d then B (i/d) (j/d) else 0) +
    ∑ l ∈ range a, A l (i/d) (j/d) * M l (i%d) (j%d)

def tableScore (r c a d : ℕ) (B : Table) (A M : Tables) : ℕ :=
  (elimRank (encodeMatrix (r*d) (c*d) (blowTable a d B A M))).length

theorem elimRank_table (A : Table) :
    elimRank (encodeMatrix r c A) = unary (toMatrix r c A).rank := by
  have e := elimRank_correct (toMatrix r c A)
  rwa [encodeFinMatrix,ofMatrix_toMatrix,encodeMatrix_trim] at e

variable {a d : ℕ} {B : Table} {A N : Tables}
    (B₀ : Matrix (Fin r) (Fin c) ℚ) (A₀ : Fin a → Matrix (Fin r) (Fin c) ℚ)
    (M₀ : Fin a → Matrix (Fin d) (Fin d) ℚ)

theorem tableScore_eq
    (b : ∀ (i : Fin r) (j : Fin c), B i j = B₀ i j)
    (hA : ∀ (l : Fin a) (i : Fin r) (j : Fin c), A l i j = A₀ l i j)
    (hN : ∀ (l : Fin a) (i j : Fin d), N l i j = M₀ l i j) :
    tableScore r c a d B A N = (PC.blow B₀ A₀ M₀).rank := by
  have eq : toMatrix (r*d) (c*d) (blowTable a d B A N) =
      (PC.blow B₀ A₀ M₀).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext i j
    rw [toMatrix,of_apply,blowTable,← Fin.sum_univ_eq_sum_range]
    change (if i.modNat.val = j.modNat.val then B i.divNat.val j.divNat.val else 0) +
      ∑ l : Fin a, A l i.divNat.val j.divNat.val * N l i.modNat.val j.modNat.val =
      PC.blow B₀ A₀ M₀ (i.divNat,i.modNat) (j.divNat,j.modNat)
    simp only [b,hA,hN,PC.blow,of_apply,Fin.ext_iff]
  rw [tableScore,elimRank_table,unary_length,eq,rank_submatrix]

end Rigidity.E3.Poly
