import Rigidity.Euclidean3.Complexity.Arithmetic.PolyDiv

/-! A Euclidean iteration which stays at its answer once the second
register reaches zero. Two rounds at least halve the second register. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def euclid (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2,p.1 % p.2)

theorem euclid_gcd (p : ℕ × ℕ) :
    (euclid p).1.gcd (euclid p).2 = p.1.gcd p.2 := by
  unfold euclid
  split
  · rfl
  exact (Nat.gcd_comm _ _).trans ((Nat.gcd_rec p.2 p.1).symm.trans (Nat.gcd_comm _ _))

theorem euclid_bound (p : ℕ × ℕ) : max (euclid p).1 (euclid p).2 ≤ max p.1 p.2 := by
  unfold euclid
  split
  · exact le_rfl
  exact max_le (le_max_right _ _) ((Nat.mod_le _ _).trans (le_max_left _ _))

theorem euclid_iter_bound (p : ℕ × ℕ) (i : ℕ) :
    max (euclid^[i] p).1 (euclid^[i] p).2 ≤ max p.1 p.2 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (euclid_bound _).trans ih

theorem euclid_halves (p : ℕ × ℕ) : 2 * (euclid (euclid p)).2 ≤ p.2 := by
  rcases p with ⟨a,b⟩
  by_cases bz : b = 0
  · simp [euclid,bz]
  have h : euclid (a,b) = (b,a%b) := if_neg bz
  rw [h]
  by_cases rz : a%b = 0
  · simp [euclid,rz]
  have h' : euclid (b,a%b) = (a%b,b%(a%b)) := if_neg rz
  rw [h']
  change 2 * (b%(a%b)) ≤ b
  have rlt := Nat.mod_lt a (Nat.pos_of_ne_zero bz)
  have lt := Nat.mod_lt b (Nat.pos_of_ne_zero rz)
  have le : b%(a%b) ≤ b - a%b := by
    rw [Nat.mod_eq_sub_mod rlt.le]
    exact Nat.mod_le _ _
  omega

theorem euclid_finish (n : ℕ) (p : ℕ × ℕ) (small : p.2 < 2^n) :
    euclid^[2*n] p = (p.1.gcd p.2,0) := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero] at small
    have e : p.2 = 0 := by omega
    rw [e,Nat.gcd_zero_right]
    exact Prod.ext rfl e
  | succ n ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    change euclid^[2*n] (euclid (euclid p)) = _
    have h := euclid_halves p
    rw [pow_succ] at small
    rw [ih _ (by omega),euclid_gcd,euclid_gcd]

theorem euclid_finish_bits (a b : ℕ) :
    euclid^[2*b.size] (a,b) = (a.gcd b,0) := euclid_finish b.size _ (Nat.lt_size_self b)

end Binary
end Rigidity.E3.Poly
