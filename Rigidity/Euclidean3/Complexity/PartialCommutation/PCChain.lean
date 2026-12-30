import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRankLoop

/-! A single homogeneous transition matrix encodes all Schur moments.
Paths start at an output, can visit the state block, and end at an input. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ μ α : Type} {d : Fin 3 → ℕ} (T : System (ι ⊕ μ) (ι ⊕ κ) α)

def System.square : System (μ ⊕ ι ⊕ κ) (μ ⊕ ι ⊕ κ) α where
  base := 0
  coeff k i := Matrix.of fun a b => match a, b with
    | .inl a, .inr (.inl b) => T.schurB.coeff k i a b
    | .inl a, .inr (.inr b) => T.schurC.coeff k i a b
    | .inr (.inl a), .inr (.inl b) => T.schurL.coeff k i a b
    | .inr (.inl a), .inr (.inr b) => T.schurA.coeff k i a b
    | _, _ => 0

@[simp] lemma System.square_base : T.square.base = 0 := rfl

theorem System.square_supported {J : Finset (Fin 3)} (h : T.Supported J) :
    T.square.Supported J := by
  intro k hk i
  ext (a|a|a) (b|b|b) <;>
    simp [square,schurL,schurA,schurB,schurC,direction,h k hk]

variable [Fintype α] (M : Point α d)

theorem System.square_eval (a : μ) (b : κ) (u v : Block.TensorIndex d) :
    T.square.eval M (.inl a,u) (.inr (.inr b),v) = T.schurC.eval M (a,u) (b,v) := rfl

lemma System.square_B (a : μ) (b : ι) (u v : Block.TensorIndex d) :
    T.square.eval M (.inl a,u) (.inr (.inl b),v) = T.schurB.eval M (a,u) (b,v) := rfl

lemma System.square_L (a b : ι) (u v : Block.TensorIndex d) :
    T.square.eval M (.inr (.inl a),u) (.inr (.inl b),v) = T.schurL.eval M (a,u) (b,v) := rfl

lemma System.square_A (a : ι) (b : κ) (u v : Block.TensorIndex d) :
    T.square.eval M (.inr (.inl a),u) (.inr (.inr b),v) = T.schurA.eval M (a,u) (b,v) := rfl

lemma System.square_col (a : (μ ⊕ ι ⊕ κ) × Block.TensorIndex d)
    (b : μ) (v : Block.TensorIndex d) :
    T.square.eval M a (.inl b,v) = 0 := by
  rcases a with ⟨a|a|a,u⟩ <;> simp [System.eval,square]

lemma System.square_row (a : κ) (u : Block.TensorIndex d)
    (b : (μ ⊕ ι ⊕ κ) × Block.TensorIndex d) :
    T.square.eval M (.inr (.inr a),u) b = 0 := by
  rcases b with ⟨b|b|b,v⟩ <;> simp [System.eval,square]

variable [Fintype ι] [Fintype μ] [Fintype κ] [DecidableEq ι] [DecidableEq μ] [DecidableEq κ]

lemma System.square_pow_col (j : ℕ) (a b : μ) (u v : Block.TensorIndex d) :
    (T.square.eval M ^ (j+1)) (.inl a,u) (.inl b,v) = 0 := by
  rw [pow_succ,Matrix.mul_apply]
  simp [System.square_col]

lemma System.square_pow_state (j : ℕ) (a : μ) (b : ι) (u v : Block.TensorIndex d) :
    (T.square.eval M ^ (j+1)) (.inl a,u) (.inr (.inl b),v) =
      (T.schurB.eval M * T.schurL.eval M ^ j) (a,u) (b,v) := by
  induction j generalizing b v with
  | zero => rw [zero_add,pow_one,pow_zero,Matrix.mul_one,System.square_B]
  | succ j ih =>
    rw [pow_succ _ (j+1),pow_succ (T.schurL.eval M) j,← Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,
      square_pow_col,square_row,zero_mul,mul_zero,sum_const_zero,zero_add,add_zero,
      square_L,ih]

theorem System.square_pow (j : ℕ) (a : μ) (b : κ) (u v : Block.TensorIndex d) :
    (T.square.eval M ^ (j+2)) (.inl a,u) (.inr (.inr b),v) =
      (T.schurB.eval M * T.schurL.eval M ^ j * T.schurA.eval M) (a,u) (b,v) := by
  rw [pow_succ _ (j+1)]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,
    square_pow_col,square_row,zero_mul,mul_zero,sum_const_zero,zero_add,add_zero,
    square_A,square_pow_state]

/-- The full detection predicate is an entrywise nonvanishing test on a
bounded sequence of positive powers, including the direct term. -/
theorem System.detects_iff_square :
    T.detects M ↔ ∃ j ≤ T.cutoff, ∃ (a : μ) (b : κ) (u v : Block.TensorIndex d),
      (T.square.eval M ^ (j+1)) (.inl a,u) (.inr (.inr b),v) ≠ 0 := by
  have entry (A : Matrix (μ × Block.TensorIndex d) (κ × Block.TensorIndex d) ℚ) :
      A ≠ 0 ↔ ∃ (a : μ) (b : κ) (u v : Block.TensorIndex d), A (a,u) (b,v) ≠ 0 := by
    constructor
    · intro h
      by_contra! z
      exact h (by ext ⟨a,u⟩ ⟨b,v⟩; exact z a b u v)
    rintro ⟨a,b,u,v,h⟩ e
    exact h (by rw [e]; rfl)
  constructor
  · rintro (h|⟨j,hj,h⟩)
    · refine ⟨0,Nat.zero_le _,?_⟩
      simpa only [zero_add,pow_one,square_eval] using (entry _).mp h
    refine ⟨j+1,hj,?_⟩
    simpa only [square_pow] using (entry _).mp h
  rintro ⟨_|j,hj,a,b,u,v,h⟩
  · simp only [zero_add,pow_one,square_eval] at h
    exact Or.inl ((entry _).mpr ⟨a,b,u,v,h⟩)
  rw [System.square_pow] at h
  exact Or.inr ⟨j,hj,(entry _).mpr ⟨a,b,u,v,h⟩⟩

end Rigidity.E3.PC
