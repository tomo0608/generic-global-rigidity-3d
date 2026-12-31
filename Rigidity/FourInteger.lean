module

public import Rigidity.Generic
public import Rigidity.FourPacking

@[expose] public section

noncomputable section
open Function Matrix Finset MvPolynomial
open scoped Classical
namespace Rigidity.Four

section Gram
variable {α β : Type} [Fintype α] [Fintype β]

lemma dot_self_zero {v : α → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => v i * v i)
    (fun i _ => mul_self_nonneg _)).mp h
  funext i
  exact mul_self_eq_zero.mp (z i (mem_univ _))

omit [Fintype α] in
lemma injective_ker (A : Matrix α β ℝ) :
    Injective A.mulVec ↔ ∀ u, A *ᵥ u = 0 → u = 0 := by
  constructor
  · intro h u hu
    exact h (hu.trans A.mulVec_zero.symm)
  · intro h u v e
    exact sub_eq_zero.mp (h (u-v) (by rw [mulVec_sub,e,sub_self]))

theorem gram_inj [DecidableEq β] (A : Matrix α β ℝ) :
    (Aᵀ * A).det ≠ 0 ↔ Injective A.mulVec := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, injective_ker, injective_ker]
  constructor
  · intro h u hu
    apply h
    rw [← mulVec_mulVec, hu, mulVec_zero]
  · intro h u hu
    apply h
    apply dot_self_zero
    have e := dotProduct_mulVec u Aᵀ (A *ᵥ u)
    rw [mulVec_mulVec,hu,dotProduct_zero,vecMul_transpose] at e
    exact e.symm

theorem gram_surj [DecidableEq α] (A : Matrix α β ℝ) :
    (A * Aᵀ).det ≠ 0 ↔ Surjective A.mulVec := by
  constructor
  · intro h u
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((A * Aᵀ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)) u
    exact ⟨Aᵀ *ᵥ v, by rwa [mulVec_mulVec]⟩
  · intro h
    have eq := gram_inj Aᵀ
    rw [transpose_transpose] at eq
    rw [eq,injective_ker]
    intro v hv
    apply dot_self_zero
    obtain ⟨u,hu⟩ := h v
    rw [mulVec_transpose] at hv
    have e := dotProduct_mulVec v A u
    rwa [hu,hv,zero_dotProduct] at e
end Gram

variable {n d : ℕ} {G : Graph n} {x : Config n d}

abbrev Index (n d : ℕ) := Fin n × Fin d
abbrev Poly (n d : ℕ) := MvPolynomial (Index n d) ℚ

def rowMatrix {R : Type} [CommRing R] (g : Slot G d → R) :
    Matrix (Edge G) (Index n d) R :=
  Matrix.of fun e i => (if i.1 = src e then g (e,i.2) else 0) -
    (if i.1 = dst e then g (e,i.2) else 0)

theorem row_apply (g : Slot G d → ℝ) (u : Config n d) :
    rowMatrix g *ᵥ flat u = rate g u := by
  funext e
  simp only [mulVec, dotProduct, rowMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, flat, rate, diff, mul_sub]
  simp only [← Finset.sum_sub_distrib]
  rw [sum_comm]
  simp [Finset.sum_sub_distrib]

def pinnedMatrix {R : Type} [CommRing R] (o : Fin n) (g : Slot G d → R) :
    Matrix (Edge G ⊕ Fin d) (Index n d) R :=
  Matrix.of fun e i => Sum.elim (fun a => rowMatrix g a i)
    (fun k => if i = (o,k) then 1 else 0) e

theorem pinned_apply (o : Fin n) (g : Slot G d → ℝ) (u : Config n d) :
    pinnedMatrix o g *ᵥ flat u = Sum.elim (rate g u) (u o) := by
  funext e
  cases e with
  | inl f => exact congrFun (row_apply g u) f
  | inr k => simp [pinnedMatrix,mulVec,dotProduct,flat]

theorem pinned_iff (o : Fin n) (g : Slot G d → ℝ) :
    Injective (pinnedMatrix o g).mulVec ↔ Rigid g := by
  rw [injective_ker]
  constructor
  · intro h u hu a b
    let v : Config n d := fun i k => u i k - u o k
    have eq : pinnedMatrix o g *ᵥ flat v = 0 := by
      rw [pinned_apply]
      funext f
      cases f with
      | inl e =>
        change rate g v e = 0
        rw [← hu e]
        simp [rate,v,diff]
      | inr k => simp [v]
    have hv := h _ eq
    funext k
    exact (sub_eq_zero.mp (show u a k - u o k = 0 from congrFun hv (a,k))).trans
      (sub_eq_zero.mp (show u b k - u o k = 0 from congrFun hv (b,k))).symm
  · intro h f hf
    let u : Config n d := fun i k => f (i,k)
    change pinnedMatrix o g *ᵥ flat u = 0 at hf
    rw [pinned_apply] at hf
    have hu := h u (fun e => congrFun hf (.inl e))
    funext i
    exact (congrFun (hu i.1 o) i.2).trans (congrFun hf (.inr i.2))

theorem row_surj (g : Slot G d → ℝ) :
    Surjective (rowMatrix g).mulVec ↔ FullRows g := by
  rw [fullRows_iff_surjective]
  constructor
  · intro h b
    obtain ⟨v,hv⟩ := h b
    exact ⟨fun i k => v (i,k),by rw [← row_apply]; exact hv⟩
  · intro h b
    obtain ⟨u,hu⟩ := h b
    exact ⟨flat u,by rwa [row_apply]⟩


def signs (G : Graph n) (m : ℕ) (x : Config n d) (i : Slot G d) : Bool :=
  decide (Even m ∧ diff x i < 0)

def signedPower (m : ℕ) (σ : Slot G d → Bool) (x : Config n d) (i : Slot G d) : ℝ :=
  (if σ i then -1 else 1) * (diff x i)^m

def symbolic (m : ℕ) (σ : Slot G d → Bool) (i : Slot G d) : Poly n d :=
  (if σ i then -1 else 1) * (X (src i.1,i.2) - X (dst i.1,i.2))^m

lemma weights_integer (G : Graph n) (m : ℕ) (x : Config n d) :
    weights G ((m:ℝ)+1) x = signedPower m (signs G m x) x := by
  funext i
  simp only [weights, add_sub_cancel_right, Real.rpow_natCast, signedPower, signs,
    decide_eq_true_eq]
  by_cases h : diff x i < 0
  · rw [abs_of_neg h,if_pos h]
    rcases Nat.even_or_odd m with he | ho
    · rw [if_pos ⟨he,h⟩, he.neg_pow]
    · rw [if_neg (fun he => Nat.not_even_iff_odd.mpr ho he.1),ho.neg_pow]
      ring
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

def evaluate (x : Config n d) : Poly n d →+* ℝ := (aeval (flat x)).toRingHom

lemma eval_sym (m : ℕ) (σ : Slot G d → Bool) (x : Config n d) (i : Slot G d) :
    evaluate x (symbolic m σ i) = signedPower m σ x i := by
  cases h : σ i <;> simp [symbolic, signedPower, evaluate, h, flat,diff]

lemma eval_row (m : ℕ) (σ : Slot G d → Bool) (x : Config n d) :
    (rowMatrix (symbolic m σ)).map (evaluate x) = rowMatrix (signedPower m σ x) := by
  ext e i
  simp only [Matrix.map_apply,rowMatrix,Matrix.of_apply,map_sub]
  split_ifs <;> simp only [map_zero,eval_sym]

lemma eval_pin (o : Fin n) (m : ℕ) (σ : Slot G d → Bool) (x : Config n d) :
    (pinnedMatrix o (symbolic m σ)).map (evaluate x) = pinnedMatrix o (signedPower m σ x) := by
  ext e i
  cases e with
  | inl e => exact congrArg (fun a : Matrix (Edge G) (Index n d) ℝ => a e i) (eval_row m σ x)
  | inr k => simp [pinnedMatrix, apply_ite]

def rowPolynomial (m : ℕ) (σ : Slot G d → Bool) : Poly n d :=
  let A := rowMatrix (symbolic m σ)
  (A * Aᵀ).det

def pinPolynomial (o : Fin n) (m : ℕ) (σ : Slot G d → Bool) : Poly n d :=
  let A := pinnedMatrix o (symbolic m σ)
  (Aᵀ * A).det

lemma map_trans {ι κ : Type} (A : Matrix ι κ (Poly n d)) (x : Config n d) :
    Aᵀ.map (evaluate x) = (A.map (evaluate x))ᵀ := rfl

theorem eval_rowPolynomial (m : ℕ) (σ : Slot G d → Bool) (x : Config n d) :
    evaluate x (rowPolynomial m σ) ≠ 0 ↔ FullRows (signedPower m σ x) := by
  unfold rowPolynomial
  dsimp only
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, map_trans, eval_row,
    gram_surj, row_surj]

theorem eval_pinPolynomial (o : Fin n) (m : ℕ) (σ : Slot G d → Bool) (x : Config n d) :
    evaluate x (pinPolynomial o m σ) ≠ 0 ↔ Rigid (signedPower m σ x) := by
  unfold pinPolynomial
  dsimp only
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, map_trans, eval_pin,
    gram_inj, pinned_iff]

lemma eval_ne (hx : AlgebraicGeneric x) (P : Poly n d) :
    evaluate x P ≠ 0 ↔ P ≠ 0 := by
  have inj : Injective (evaluate x) := hx
  rw [← map_zero (evaluate x), Ne, inj.eq_iff]

/-- A fixed placement supplies precisely the sign pattern in this criterion. -/
theorem generic_independent_iff (m : ℕ) (hx : AlgebraicGeneric x) :
    IndependentAt G ((m:ℝ)+1) x ↔ rowPolynomial m (signs G m x) ≠ 0 := by
  unfold IndependentAt
  rw [weights_integer, ← eval_rowPolynomial,eval_ne hx]

theorem generic_infRigid_iff (o : Fin n) (m : ℕ) (hx : AlgebraicGeneric x) :
    InfRigid G ((m:ℝ)+1) x ↔ pinPolynomial o m (signs G m x) ≠ 0 := by
  change Rigid (weights G ((m:ℝ)+1) x) ↔ _
  rw [weights_integer, ← eval_pinPolynomial,eval_ne hx]

theorem generic_infRigid_of_witness (o : Fin n) (m : ℕ) (hx : AlgebraicGeneric x)
    (y : Config n d) (hy : Rigid (signedPower m (signs G m x) y)) :
    InfRigid G ((m:ℝ)+1) x := by
  rw [generic_infRigid_iff o m hx]
  intro h
  exact (eval_pinPolynomial o m (signs G m x) y).mpr hy (by rw [h,map_zero])

theorem generic_independent_of_witness (m : ℕ) (hx : AlgebraicGeneric x)
    (y : Config n d) (hy : FullRows (signedPower m (signs G m x) y)) :
    IndependentAt G ((m:ℝ)+1) x := by
  rw [generic_independent_iff m hx]
  intro h
  exact (eval_rowPolynomial m (signs G m x) y).mpr hy (by rw [h,map_zero])

end Rigidity.Four
