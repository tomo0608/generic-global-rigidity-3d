import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSchurRank

/-! The polynomial numerator of the Schur complement vanishes exactly
when the constant block and the first n moments vanish. The proof uses
the adjugate identity and its degree bound. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.PC.Schur

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι]
  (L : Matrix ι ι ℚ) (A : Matrix ι κ ℚ) (B : Matrix μ ι ℚ) (D : Matrix μ κ ℚ)

def lead : Matrix ι ι P := 1 - (X : P) • L.map C

def moment (j : ℕ) : Matrix μ κ P :=
  (B * L^j).map C * ((lead L).adjugate * A.map C)

def numerator : Matrix μ κ P :=
  (lead L).det • D.map C - (X : P) • moment L A B 0

omit [Fintype ι] in
lemma lead_degree (i j) : (lead L i j).natDegree ≤ 1 := by
  rw [lead,sub_apply,smul_apply,smul_eq_mul,Matrix.map_apply]
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (natDegree_mul_le.trans (by simp))
  rw [Matrix.one_apply]
  split <;> simp

omit [Fintype ι] in
lemma lead_zero : (lead L).map (evalRingHom 0) = 1 := by
  ext i j
  simp [lead,Matrix.one_apply,apply_ite]

lemma det_at_zero : evalRingHom 0 (lead L).det = 1 := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply,lead_zero,det_one]

lemma det_nonzero : (lead L).det ≠ 0 := by
  intro h
  have eq := det_at_zero L
  rw [h,map_zero] at eq
  exact zero_ne_one eq

lemma moment_degree (j : ℕ) (i k) : (moment L A B j i k).natDegree ≤ Fintype.card ι - 1 := by
  rw [moment,mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply natDegree_mul_le.trans
  rw [Matrix.map_apply,natDegree_C,zero_add,mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro b _
  apply natDegree_mul_le.trans
  rw [Matrix.map_apply,natDegree_C,add_zero]
  exact adj_bound _ (lead_degree L) _ _

lemma recursion (j : ℕ) :
    moment L A B j - (X : P) • moment L A B (j+1) =
      (lead L).det • (B * L^j * A).map C := by
  let V := (lead L).adjugate * A.map C
  let R := (B * L^j).map C
  have eq : V - (X : P) • (L.map C * V) = (lead L).det • A.map C := by
    calc
      _ = lead L * V := by rw [lead,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
      _ = _ := by rw [show V = _ from rfl,← Matrix.mul_assoc,mul_adjugate,
        Matrix.smul_mul,Matrix.one_mul]
  calc
    _ = R * (V - (X : P) • (L.map C * V)) := by
      rw [moment,moment,pow_succ,← Matrix.mul_assoc B,Matrix.map_mul (M := L),
        Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc R (L.map C) V]
    _ = _ := by rw [eq,Matrix.mul_smul,Matrix.map_mul]


private lemma zero_test (Y : Matrix μ κ P) (Z : Matrix μ κ ℚ)
    (eq : (X : P) • Y = (lead L).det • Z.map C) : Z = 0 := by
  ext i j
  have h := congrArg (evalRingHom 0) (congrArg (fun M : Matrix μ κ P => M i j) eq)
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,map_mul,det_at_zero] at h
  simpa using h.symm

private lemma cancel_X {Y : Matrix μ κ P} (h : (X : P) • Y = 0) : Y = 0 := by
  apply Matrix.ext
  intro i j
  have e : X * Y i j = 0 := congrArg (fun Z : Matrix μ κ P => Z i j) h
  exact (mul_eq_zero.mp e).resolve_left X_ne_zero

lemma all_of_zero (zero : moment L A B 0 = 0) (j : ℕ) : B * L^j * A = 0 := by
  have step (j : ℕ) (h : moment L A B j = 0) :
      B * L^j * A = 0 ∧ moment L A B (j+1) = 0 := by
    have e := recursion L A B j
    rw [h,zero_sub,← smul_neg] at e
    have z := zero_test L _ _ e
    rw [z,Matrix.map_zero _ (map_zero C),smul_zero,smul_neg,neg_eq_zero] at e
    exact ⟨z,cancel_X e⟩
  have h (j : ℕ) : moment L A B j = 0 := by
    induction j with
    | zero => exact zero
    | succ j ih => exact (step j ih).2
  exact (step j (h j)).1

lemma moment_zero_iff :
    moment L A B 0 = 0 ↔ ∀ j < Fintype.card ι, B * L^j * A = 0 := by
  constructor
  · exact fun h j _ => all_of_zero L A B h j
  intro h
  have eq (j : ℕ) (hj : j ≤ Fintype.card ι) :
      moment L A B 0 = (X : P)^j • moment L A B j := by
    induction j with
    | zero => rw [pow_zero,one_smul]
    | succ j ih =>
      have e := recursion L A B j
      rw [h j hj,Matrix.map_zero _ (map_zero C),smul_zero,sub_eq_zero] at e
      rw [ih (Nat.le_of_succ_le hj),e,pow_succ,smul_smul]
  apply Matrix.ext
  intro i k
  by_cases n : Fintype.card ι = 0
  · letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp n
    simp [moment,mul_apply]
  by_contra bad
  have nz : moment L A B (Fintype.card ι) i k ≠ 0 := by
    intro z
    apply bad
    rw [eq _ le_rfl,Matrix.smul_apply,z,smul_zero,Matrix.zero_apply]
  have deg := moment_degree L A B 0 i k
  rw [eq _ le_rfl,Matrix.smul_apply,smul_eq_mul,
    natDegree_mul (pow_ne_zero _ X_ne_zero) nz,natDegree_X_pow] at deg
  omega

theorem numerator_zero :
    numerator L A B D = 0 ↔ D = 0 ∧ ∀ j < Fintype.card ι, B * L^j * A = 0 := by
  rw [numerator,sub_eq_zero,← moment_zero_iff]
  constructor
  · intro h
    have z := zero_test L _ _ h.symm
    rw [z,Matrix.map_zero _ (map_zero C),smul_zero,eq_comm] at h
    exact ⟨z,cancel_X h⟩
  rintro ⟨rfl,h⟩
  rw [h,Matrix.map_zero _ (map_zero C),smul_zero,smul_zero]

end Rigidity.E3.PC.Schur

namespace Rigidity.E3.PC

/-- Every nonzero moment is detected by the first n moments. -/
theorem schur_all {ι κ μ : Type} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℚ) (A : Matrix ι κ ℚ) (B : Matrix μ ι ℚ) :
    (∃ j : ℕ, B * L^j * A ≠ 0) ↔ ∃ j < Fintype.card ι, B * L^j * A ≠ 0 := by
  constructor
  · rintro ⟨j,h⟩
    by_contra! all
    exact h (Schur.all_of_zero L A B ((Schur.moment_zero_iff L A B).mpr all) j)
  rintro ⟨j,_,h⟩
  exact ⟨j,h⟩

end Rigidity.E3.PC
