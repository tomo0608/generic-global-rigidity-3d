import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact elimination on a rectangular rational matrix. A pivot leaves a zero
row and column in place. The determinant identity holds even when the row
or column tuple contains repetitions or includes a previously used pivot. -/

open Matrix Module

namespace Rigidity.E3.PC.Elimination
variable {ι κ : Type} {k n : ℕ}

/-- Eliminate the row and column through the chosen pivot. -/
def update (A : Matrix ι κ ℚ) (i : ι) (j : κ) : Matrix ι κ ℚ :=
  .of fun a b => A a b - A a j * A i b / A i j

lemma update_row (A : Matrix ι κ ℚ) (i : ι) (j : κ) (h : A i j ≠ 0) (b : κ) :
    update A i j i b = 0 := by
  simp [update, mul_div_cancel_left₀ _ h]

lemma update_col (A : Matrix ι κ ℚ) (i : ι) (j : κ) (h : A i j ≠ 0) (a : ι) :
    update A i j a j = 0 := by
  simp [update, mul_div_cancel_right₀ _ h]

private def split (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by rintro (a|a) <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

/-- Prepend the pivot indices as a common border to a square submatrix. -/
lemma border_det (A : Matrix ι κ ℚ) (i : ι) (j : κ) (h : A i j ≠ 0)
    (r : Fin n → ι) (c : Fin n → κ) :
    (A.submatrix (vecCons i r) (vecCons j c)).det =
      A i j * ((update A i j).submatrix r c).det := by
  let P : Matrix Unit Unit ℚ := .of fun _ _ => A i j
  let C : Matrix (Fin n) Unit ℚ := .of fun a _ => A (r a) j
  let R : Matrix Unit (Fin n) ℚ := .of fun _ b => A i (c b)
  letI : Invertible P := {
    invOf := Matrix.of fun _ _ => (A i j)⁻¹
    invOf_mul_self := by ext a b; simp [P, Matrix.mul_apply, Matrix.one_apply, h]
    mul_invOf_self := by ext a b; simp [P, Matrix.mul_apply, Matrix.one_apply, h] }
  have get (a b : Unit) : (⅟ P) a b = (A i j)⁻¹ := rfl
  have eq : (A.submatrix (vecCons i r) (vecCons j c)).submatrix (split n) (split n) =
      fromBlocks P R C (A.submatrix r c) := by
    ext (a|a) (b|b) <;> simp [split, P, R, C]
  have schur : A.submatrix r c - C * ⅟ P * R = (update A i j).submatrix r c := by
    ext a b
    simp only [sub_apply, submatrix_apply, mul_apply, Fintype.sum_unique, get,
      C, R, of_apply, update, div_eq_mul_inv]
    ring
  rw [← det_submatrix_equiv_self (split n), eq, det_fromBlocks₁₁, det_unique, schur]
  rfl

lemma update_det (A : Matrix ι κ ℚ) (i : ι) (j : κ) (h : A i j ≠ 0)
    (r : Fin n → ι) (c : Fin n → κ) :
    ((update A i j).submatrix r c).det =
      (A.submatrix (vecCons i r) (vecCons j c)).det / A i j := by
  rw [border_det A i j h, mul_div_cancel_left₀ _ h]

theorem rank_update [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) (i : ι) (j : κ)
    (h : A i j ≠ 0) : (update A i j).rank + 1 = A.rank := by
  apply le_antisymm
  · obtain ⟨r, c, nz⟩ := rank_minor (update A i j)
    apply minor_le_rank A (r := vecCons i r) (c := vecCons j c)
    rw [border_det A i j h]
    exact mul_ne_zero h nz
  · let U := Submodule.span ℚ (Set.range (update A i j).col)
    let W := Submodule.span ℚ ({A.col j} : Set (ι → ℚ))
    have le : Submodule.span ℚ (Set.range A.col) ≤ U ⊔ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      refine Submodule.mem_sup.mpr ⟨(update A i j).col b, Submodule.subset_span ⟨b,rfl⟩,
        (A i b / A i j) • A.col j, Submodule.mem_span_singleton.mpr ⟨_,rfl⟩, ?_⟩
      funext a
      change A a b - A a j * A i b / A i j + A i b / A i j * A a j = A a b
      ring
    have nz : A.col j ≠ 0 := fun eq => h (congrFun eq i)
    have one : finrank ℚ W = 1 := finrank_span_singleton nz
    have dim := U.finrank_sup_add_finrank_inf_eq W
    rw [one] at dim
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono le).trans ((Nat.le_add_right _ _).trans_eq dim)

/-- A minor of order `n`, with index tuples allowed to repeat. -/
def HasMinor (A : Matrix ι κ ℚ) (n : ℕ) (z : ℚ) : Prop :=
  ∃ (s : Fin n → ι) (t : Fin n → κ), (A.submatrix s t).det = z

/-- After `k` pivots all minors share one nonzero denominator of order `k`. -/
def Invariant (A B : Matrix ι κ ℚ) (k : ℕ) : Prop :=
  ∃ (r : Fin k → ι) (c : Fin k → κ), (A.submatrix r c).det ≠ 0 ∧
    ∀ (n : ℕ) (x : Fin n → ι) (y : Fin n → κ),
      HasMinor A (k+n) ((A.submatrix r c).det * (B.submatrix x y).det)

namespace Invariant
variable {A B : Matrix ι κ ℚ}

theorem start (A : Matrix ι κ ℚ) : Invariant A A 0 := by
  refine ⟨Fin.elim0, Fin.elim0, by rw [det_isEmpty]; exact one_ne_zero, ?_⟩
  intro n x y
  rw [det_isEmpty, one_mul, zero_add]
  exact ⟨x,y,rfl⟩

theorem step (inv : Invariant A B k) (i : ι) (j : κ) (nz : B i j ≠ 0) :
    Invariant A (update B i j) (k+1) := by
  obtain ⟨r,c,h,all⟩ := inv
  have one := all 1 (fun _ => i) (fun _ => j)
  rw [det_fin_one, submatrix_apply] at one
  obtain ⟨s,t,e⟩ := one
  refine ⟨s, t, by rw [e]; exact mul_ne_zero h nz, ?_⟩
  intro n x y
  have p := all (n+1) (vecCons i x) (vecCons j y)
  rw [border_det B i j nz, ← mul_assoc, ← e, show k+(n+1) = k+1+n by omega] at p
  exact p

theorem minor (inv : Invariant A B k) (x : Fin n → ι) (y : Fin n → κ) :
    ∃ (s : Fin (k+n) → ι) (t : Fin (k+n) → κ) (r : Fin k → ι) (c : Fin k → κ),
      (A.submatrix r c).det ≠ 0 ∧
        (B.submatrix x y).det = (A.submatrix s t).det / (A.submatrix r c).det := by
  obtain ⟨r,c,h,all⟩ := inv
  obtain ⟨s,t,e⟩ := all n x y
  exact ⟨s,t,r,c,h,by rw [e,mul_div_cancel_left₀ _ h]⟩

theorem entry (inv : Invariant A B k) (a : ι) (b : κ) :
    ∃ (s : Fin (k+1) → ι) (t : Fin (k+1) → κ) (r : Fin k → ι) (c : Fin k → κ),
      (A.submatrix r c).det ≠ 0 ∧ B a b = (A.submatrix s t).det / (A.submatrix r c).det := by
  obtain ⟨s,t,r,c,h,e⟩ := inv.minor (n := 1) (fun _ => a) (fun _ => b)
  rw [det_fin_one, submatrix_apply] at e
  exact ⟨s,t,r,c,h,e⟩

theorem le_rank [Fintype ι] [Fintype κ] (inv : Invariant A B k) : k ≤ A.rank := by
  obtain ⟨r,c,h,_⟩ := inv
  exact minor_le_rank A h

end Invariant

end Rigidity.E3.PC.Elimination
