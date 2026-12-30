import Rigidity.StarReduction
import Mathlib.Data.ZMod.Basic
open Matrix Finset
namespace Rigidity.Star.Packed

abbrev P : ℕ := 65537
abbrev B : ℕ := 1099511627776

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * pack n (fun j => f (j+1))

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

def check : ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, _ => true
  | n+1, x, f => (x % B % P == f 0) && check n (x / B) (fun j => f (j+1))

lemma total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_castSucc]; rfl

lemma check_sound (n : ℕ) (f g : ℕ → ℕ) (bound : ∀ j, j < n → f j < B)
    (h : check n (pack n f) g = true) : ∀ j, j < n → f j % P = g j := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have h0 := bound 0 (Nat.succ_pos n)
    rw [pack,check,Bool.and_eq_true,beq_iff_eq,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h0,Nat.add_mul_div_left _ _ (by decide : 0 < B),
      Nat.div_eq_of_lt h0,zero_add] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j =>
      exact ih (fun k => f (k+1)) (fun k => g (k+1))
        (fun k hk => bound _ (Nat.succ_lt_succ hk)) h.2 j (Nat.lt_of_succ_lt_succ hj)

abbrev Table := ℕ → ℕ → ℕ

def product (a : ℕ → ℕ) (b : Table) (j : ℕ) :=
  ∑ k : Fin 51, a k.val % P * (b k.val j % P)

lemma small (a : ℕ → ℕ) (b : Table) (j : ℕ) : product a b j < B := by
  calc
    _ ≤ ∑ _ : Fin 51, 65536 * 65536 := by
      apply sum_le_sum
      intro k _
      exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < P)))
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < P)))
    _ < B := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; decide

lemma packed_product (n : ℕ) (a : ℕ → ℕ) (b : Table) :
    total 51 (fun k => a k % P * pack n (fun j => b k j % P)) =
      pack n (product a b) := by
  rw [total_eq]
  induction n generalizing b with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,mul_add,sum_add_distrib]
    rw [show (fun j => product a b (j+1)) = product a (fun i j => b i (j+1)) from rfl]
    rw [← ih,Finset.mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

def verify (a b : Table) (i : ℕ) : Bool :=
  check 51 (total 51 (fun k => a i k % P * pack 51 (fun j => b k j % P)))
    (fun j => if i = j then 1 else 0)

def matrix (a : Table) : Matrix (Fin 51) (Fin 51) (ZMod P) :=
  Matrix.of fun i j => (a i.val j.val : ZMod P)

theorem verify_sound (a b : Table) (h : ∀ i : Fin 51, verify a b i.val = true) :
    matrix a * matrix b = 1 := by
  ext i j
  have hi := h i
  unfold verify at hi
  rw [packed_product] at hi
  have he := check_sound 51 _ _ (fun k _ => small (a i.val) b k) hi j.val j.isLt
  have hc := congrArg (fun x : ℕ => (x : ZMod P)) he
  simpa [product,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_mod,Matrix.mul_apply,
    matrix,Matrix.one_apply,Fin.ext_iff,apply_ite] using hc

theorem verify_det (a b : Table) (h : ∀ i : Fin 51, verify a b i.val = true) :
    (matrix a).det ≠ 0 := by
  have e := congrArg Matrix.det (verify_sound a b h)
  rw [det_mul,det_one] at e
  letI : Fact (1 < P) := ⟨by decide⟩
  exact left_ne_zero_of_mul_eq_one e
end Rigidity.Star.Packed
