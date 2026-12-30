import Rigidity.Euclidean3.Complexity.Arithmetic.PolyRat
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! Polynomial bit lengths for rational minors. A single diagonal
scaling clears all the denominators row by row. Each scaled entry has
one factor from each column of the row, and the permutation expansion
introduces at most n! terms. The bounds include empty determinants. -/
noncomputable section
open Finset Matrix
namespace Rigidity.E3.Poly

variable {n m k l h h' : ℕ} {ι κ ρ : Type*}

/-- Bit bound for an order-n minor of a rational matrix of height at most h. -/
def minorBound (n h : ℕ) := n*n + h*n*n + 1

theorem minorBound_mono (a : m ≤ n) (b : h ≤ h') : minorBound m h ≤ minorBound n h' :=
  Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul a a) (Nat.mul_le_mul (Nat.mul_le_mul b a) a))

namespace Minor

variable [Fintype ι] [DecidableEq ι]

theorem integer_det_le (Z : Matrix ι ι ℤ) {x : ℕ} (le : ∀ i j, (Z i j).natAbs ≤ x) :
    Z.det.natAbs ≤ (Fintype.card ι).factorial * x ^ Fintype.card ι := by
  have b : ∀ i j, |Z i j| ≤ (x : ℤ) := by
    intro i j
    rw [Int.abs_eq_natAbs,Nat.cast_le]
    exact le i j
  have a := Matrix.det_le (A := Z) (abv := AbsoluteValue.abs) (x := (x : ℤ)) b
  change |Z.det| ≤ _ at a
  rw [Int.abs_eq_natAbs,nsmul_eq_mul,← Nat.cast_pow,← Nat.cast_mul,Nat.cast_le] at a
  exact a

theorem factorial_le (n : ℕ) : n.factorial ≤ 2^(n*n) := by
  rw [pow_mul]
  exact n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable (A : Matrix ι ι ℚ)

def rowDen (i : ι) : ℕ := ∏ j, (A i j).den

def scaled : Matrix ι ι ℤ := Matrix.of fun i j =>
  ((∏ k ∈ univ.erase j, (A i k).den : ℕ) : ℤ) * (A i j).num

omit [DecidableEq ι] in
theorem rowDen_pos (i : ι) : 0 < rowDen A i :=
  prod_pos fun j _ => (A i j).den_pos

theorem scaled_eq :
    (scaled A).map (fun z => (z : ℚ)) = diagonal (fun i => (rowDen A i : ℚ)) * A := by
  ext i j
  rw [diagonal_mul,Matrix.map_apply,scaled,Matrix.of_apply,Int.cast_mul,Int.cast_natCast,
    rowDen,← prod_erase_mul univ (fun k => (A i k).den) (mem_univ j),Nat.cast_mul,
    mul_assoc,Rat.den_mul_eq_num]

theorem det_eq :
    A.det = Rat.divInt (scaled A).det (∏ i, rowDen A i : ℕ) := by
  have pos : 0 < ∏ i, rowDen A i := prod_pos fun i _ => rowDen_pos A i
  rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (Nat.cast_ne_zero.mpr pos.ne'),
    Int.cast_det,scaled_eq,Matrix.det_mul,Matrix.det_diagonal,Nat.cast_prod,mul_comm]

variable (height : ∀ i j, ratHeight (A i j) ≤ h)
include height

omit [DecidableEq ι] [Fintype ι] in
theorem den_le (i j : ι) : (A i j).den ≤ 2^h :=
  (Nat.size_le.mp ((le_max_right _ _).trans (height i j))).le

omit [DecidableEq ι] in
theorem prod_den_le : (∏ i, rowDen A i) ≤ 2^(h*Fintype.card ι*Fintype.card ι) := by
  calc
    _ ≤ ∏ _i : ι, ∏ _j : ι, 2^h :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
        prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => den_le A height i j
    _ = _ := by simp only [prod_const,card_univ,pow_mul]

theorem scaled_le (i j : ι) : ((scaled A) i j).natAbs ≤ 2^(h*Fintype.card ι) := by
  rw [scaled,Matrix.of_apply,Int.natAbs_mul,Int.natAbs_natCast]
  have num : (A i j).num.natAbs ≤ 2^h :=
    (Nat.size_le.mp ((le_max_left _ _).trans (height i j))).le
  calc
    _ ≤ (∏ _k ∈ univ.erase j, 2^h) * 2^h :=
      Nat.mul_le_mul
        (prod_le_prod (fun _ _ => Nat.zero_le _) fun k _ => den_le A height i k) num
    _ = _ := by
      rw [prod_erase_mul univ (fun _ : ι => 2^h) (mem_univ j),prod_const,card_univ,pow_mul]

theorem scaled_det_le :
    (scaled A).det.natAbs ≤ 2^(Fintype.card ι * Fintype.card ι + h*Fintype.card ι*Fintype.card ι) := by
  apply (integer_det_le (scaled A) (scaled_le A height)).trans
  rw [pow_add,pow_mul 2 (h*Fintype.card ι)]
  exact Nat.mul_le_mul_right _ (factorial_le _)

end Minor

theorem ratHeight_det_card [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ)
    (height : ∀ i j, ratHeight (A i j) ≤ h) :
    ratHeight A.det ≤ minorBound (Fintype.card ι) h := by
  rw [Minor.det_eq A]
  apply ratHeight_divInt _ _ (Nat.succ_pos _)
  · apply Nat.size_le.mpr
    exact (Minor.scaled_det_le A height).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  rw [Int.natAbs_natCast,Nat.size_le]
  apply (Minor.prod_den_le A height).trans_lt
  exact Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.lt_succ_of_le (Nat.le_add_left _ _))

theorem ratHeight_det (A : Matrix (Fin n) (Fin n) ℚ)
    (height : ∀ i j, ratHeight (A i j) ≤ h) : ratHeight A.det ≤ minorBound n h := by
  simpa only [Fintype.card_fin] using ratHeight_det_card A height

variable (A : Matrix ι κ ℚ) (height : ∀ i j, ratHeight (A i j) ≤ h)
include height

/-- The index maps may select rows and columns in any order, with repetition. -/
theorem ratHeight_minor_card [Fintype ρ] [DecidableEq ρ] (f : ρ → ι) (g : ρ → κ) :
    ratHeight (A.submatrix f g).det ≤ minorBound (Fintype.card ρ) h :=
  ratHeight_det_card _ (fun i j => height (f i) (g j))

theorem ratHeight_minor (f : Fin k → ι) (g : Fin k → κ) :
    ratHeight (A.submatrix f g).det ≤ minorBound k h :=
  ratHeight_det _ (fun i j => height (f i) (g j))

/-- Height of a pivot quotient. The two minors can have different orders.
The estimate also holds for division by zero under the field convention. -/
theorem ratHeight_minor_div (f : Fin k → ι) (g : Fin k → κ) (r : Fin l → ι) (c : Fin l → κ) :
    ratHeight ((A.submatrix f g).det / (A.submatrix r c).det) ≤
      minorBound k h + minorBound l h :=
  (ratHeight_div _ _).trans
    (Nat.add_le_add (ratHeight_minor A height f g) (ratHeight_minor A height r c))

theorem ratHeight_minor_div_le (f : Fin k → ι) (g : Fin k → κ) (r : Fin l → ι) (c : Fin l → κ)
    (hk : k ≤ n) (hl : l ≤ n) :
    ratHeight ((A.submatrix f g).det / (A.submatrix r c).det) ≤ 2 * minorBound n h := by
  rw [two_mul]
  exact (ratHeight_minor_div A height f g r c).trans
    (Nat.add_le_add (minorBound_mono hk le_rfl) (minorBound_mono hl le_rfl))

end Rigidity.E3.Poly
