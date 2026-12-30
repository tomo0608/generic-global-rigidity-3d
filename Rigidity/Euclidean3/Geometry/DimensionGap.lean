import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A polynomial threshold for decreasing one of three dimensions.
An elementary sieve gives a positive integer coprime to bc in every
interval of length 2 · 4^ω(bc). Bounding the contribution of the small
prime factors separately makes that length sublinear in a. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.PC

namespace Sieve

/-- Positive integers up to n surviving the primes in S. -/
def survivors (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Ioc 0 n).filter fun x => ∀ p ∈ S, ¬p ∣ x

def density (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p : ℚ))

variable {S : Finset ℕ} {p : ℕ}

lemma survives (x n : ℕ) :
    x ∈ survivors S n ↔ (0 < x ∧ x ≤ n) ∧ ∀ q ∈ S, ¬q ∣ x := by
  simp only [survivors,mem_filter,mem_Ioc]

/-- Adding a new prime removes exactly the surviving multiples of p. -/
lemma split_count (all : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (fresh : p ∉ S) (n : ℕ) :
    (survivors (insert p S) n).card + (survivors S (n/p)).card = (survivors S n).card := by
  have rest : survivors (insert p S) n = (survivors S n).filter (fun x => ¬p ∣ x) := by
    ext x
    simp [survives,and_assoc,and_comm,and_left_comm]
  have mult : (survivors S (n/p)).card = ((survivors S n).filter (p ∣ ·)).card := by
    apply card_bij (fun x _ => x * p)
    · intro x hx
      obtain ⟨⟨pos,b⟩,ok⟩ := (survives x _).mp hx
      refine mem_filter.mpr ⟨(survives _ _).mpr ⟨⟨Nat.mul_pos pos hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp b⟩,?_⟩,dvd_mul_left p x⟩
      intro q hq h
      have e := (Nat.prime_dvd_prime_iff_eq (all q hq) hp).mp
        (((all q hq).dvd_mul.mp h).resolve_left (ok _ hq))
      exact fresh (e ▸ hq)
    · intro _ _ _ _ e
      exact Nat.eq_of_mul_eq_mul_right hp.pos e
    intro y hy
    obtain ⟨m,h⟩ := mem_filter.mp hy
    obtain ⟨x,rfl⟩ := h
    obtain ⟨⟨pos,b⟩,ok⟩ := (survives _ _).mp m
    refine ⟨x,(survives _ _).mpr ⟨⟨Nat.pos_of_mul_pos_left pos,?_⟩,?_⟩,mul_comm _ _⟩
    · rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
      exact b
    exact fun q hq h => ok q hq (dvd_mul_of_dvd_right h _)
  rw [rest,mult,add_comm]
  exact filter_card_add_filter_neg_card_eq_card (p ∣ ·)

lemma density_bounds (all : ∀ q ∈ S, Nat.Prime q) :
    0 ≤ density S ∧ density S ≤ 1 ∧ 1 ≤ (2 : ℚ)^S.card * density S := by
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert p S fresh ih =>
    have hp : (2 : ℚ) ≤ p := by exact_mod_cast (all p (mem_insert_self _ _)).two_le
    have pos : (0 : ℚ) < p := by linarith
    have lo : (1:ℚ)/2 ≤ 1 - 1 / p := by
      have h : (1:ℚ)/p ≤ 1/2 := (div_le_div_iff₀ pos (by norm_num)).mpr (by linarith)
      linarith
    have up : 1 - 1 / (p : ℚ) ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) pos.le)
    obtain ⟨a,b,c⟩ := ih (fun q h => all q (mem_insert_of_mem h))
    rw [show density (insert p S) = (1 - 1/(p : ℚ)) * density S from prod_insert fresh,
      card_insert_of_not_mem fresh,pow_succ]
    refine ⟨mul_nonneg (by linarith) a,?_,?_⟩
    · exact (mul_le_of_le_one_left a up).trans b
    calc
      _ ≤ (2 : ℚ)^S.card * density S := c
      _ = (2 : ℚ)^S.card * 2 * ((1/2) * density S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lo a) (by positivity)

lemma floor_error (hp : 0 < p) (n : ℕ) :
    0 ≤ (n : ℚ) / p - ↑(n/p) ∧ (n : ℚ) / p - ↑(n/p) ≤ 1 := by
  have pos : (0 : ℚ) < p := by exact_mod_cast hp
  constructor
  · rw [sub_nonneg,le_div_iff₀ pos]
    exact_mod_cast Nat.div_mul_le_self n p
  rw [sub_le_iff_le_add',div_le_iff₀ pos]
  have h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n/p))
  exact_mod_cast h.le

/-- Each new sieve step combines two earlier errors and a floor error
of size at most one. -/
lemma discrepancy (all : ∀ q ∈ S, Nat.Prime q) (n : ℕ) :
    |((survivors S n).card : ℚ) - n * density S| ≤ 2^S.card - 1 := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp [survivors,density]
  | @insert p S fresh ih =>
    have hp := all p (mem_insert_self _ _)
    have old : ∀ q ∈ S, Nat.Prime q := fun q h => all q (mem_insert_of_mem h)
    obtain ⟨pos,le,_⟩ := density_bounds old
    have count : ((survivors (insert p S) n).card : ℚ) =
        (survivors S n).card - ((survivors S (n/p)).card : ℚ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast split_count old hp fresh n
    have den : density (insert p S) = (1 - 1/(p : ℚ)) * density S := prod_insert fresh
    have e : ((survivors (insert p S) n).card : ℚ) - n * density (insert p S) =
        ((survivors S n).card - (n : ℚ) * density S) -
        ((survivors S (n/p)).card - (↑(n/p) : ℚ) * density S) +
        ((n : ℚ) / p - ↑(n/p)) * density S := by
      rw [count,den]
      ring
    obtain ⟨hl,hu⟩ := floor_error hp.pos n
    have lo := mul_nonneg hl pos
    have hi := (mul_le_of_le_one_left pos hu).trans le
    obtain ⟨a,b⟩ := abs_le.mp (ih old n)
    obtain ⟨c,d⟩ := abs_le.mp (ih old (n/p))
    rw [e,card_insert_of_not_mem fresh,pow_succ,abs_le]
    constructor <;> linarith only [lo,hi,a,b,c,d]

/-- There is a survivor in every interval of 2 · 4^|S| consecutive
positive integers. -/
theorem in_interval (all : ∀ q ∈ S, Nat.Prime q) (m n : ℕ)
    (width : m + 2 * 4^S.card ≤ n) :
    ∃ t, m < t ∧ t ≤ n ∧ ∀ p ∈ S, ¬p ∣ t := by
  have a := (abs_le.mp (discrepancy all m)).2
  have b := (abs_le.mp (discrepancy all n)).1
  obtain ⟨pos,_,lo⟩ := density_bounds all
  have le : (m : ℚ) + 2 * 4^S.card ≤ n := by exact_mod_cast width
  have step : (m : ℚ) * density S + 2 * 2^S.card ≤ n * density S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le pos)
    rw [add_mul,show (4 : ℚ) = 2 * 2 by norm_num,mul_pow,← mul_assoc, mul_assoc (2 * _) _ _]
    have hp : (0 : ℚ) ≤ 2 * 2^S.card := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
    exact add_le_add_left (le_mul_of_one_le_right hp lo) _
  have strict : (survivors S m).card < (survivors S n).card := by
    have h : ((survivors S m).card : ℚ) < (survivors S n).card := by linarith only [a,b,step]
    exact_mod_cast h
  obtain ⟨t,ht,out⟩ := exists_mem_not_mem_of_card_lt_card strict
  obtain ⟨⟨pos,up⟩,ok⟩ := (survives _ _).mp ht
  exact ⟨t,lt_of_not_ge fun small => out ((survives _ _).mpr ⟨⟨pos,small⟩,ok⟩),up,ok⟩

end Sieve

/-- The fourth power of 4^ω(m) is at most 256^256 times m. There are
at most 256 small factors, and every larger prime contributes at least 256. -/
lemma prime_count_bound {m : ℕ} (hm : 0 < m) :
    (4^m.primeFactors.card)^4 ≤ 256^256 * m := by
  let S := m.primeFactors
  let small := S.filter (· < 256)
  let large := S.filter fun p => ¬p < 256
  have low : small.card ≤ 256 := by
    rw [← card_range 256]
    apply card_le_card
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  have high : (∏ _ ∈ large, (256 : ℕ)) ≤ ∏ p ∈ large, p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ h => le_of_not_gt (mem_filter.mp h).2)
  have dvd : (∏ p ∈ large, p) ∣ m :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ S)) (Nat.prod_primeFactors_dvd m)
  have eq : (4^S.card)^4 = ∏ _ ∈ S, (256 : ℕ) := by
    rw [prod_const,← pow_mul,Nat.mul_comm,pow_mul]
    rfl
  rw [eq,← prod_filter_mul_prod_filter_not S (· < 256)]
  apply Nat.mul_le_mul
  · rw [prod_const]
    exact Nat.pow_le_pow_right (by decide) low
  exact high.trans (Nat.le_of_dvd hm dvd)

/-- A quadratic threshold for shrinking the largest of three block sizes. -/
def gapBound (s : ℕ) : ℕ := 4 * 256^128 * (s+1)^2

private lemma gap_calculation {s a k c : ℕ}
    (ha : 4 * c * (s+1)^2 < a) (h : (4^k)^4 ≤ c^2 * a^2) :
    (s+1) * (2 * 4^k) < a := by
  apply (Nat.pow_lt_pow_iff_left (show 4 ≠ 0 by decide)).mp
  calc
    _ = (s+1)^4 * 2^4 * (4^k)^4 := by ring
    _ ≤ (s+1)^4 * 2^4 * (c^2 * a^2) := Nat.mul_le_mul_left _ h
    _ = (4*c*(s+1)^2)^2 * a^2 := by ring
    _ < a^2 * a^2 := Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr ha)
      (pow_pos (Nat.zero_lt_of_lt ha) _)
    _ = a^4 := by ring

lemma gap_width {s a b c : ℕ} (ha : gapBound s < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) :
    (s+1) * (2 * 4^(b*c).primeFactors.card) < a := by
  apply gap_calculation (c := 256^128) ha
  apply (prime_count_bound (Nat.mul_pos hb hc)).trans
  rw [← pow_mul,show 128 * 2 = 256 by decide,pow_two a]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ba ca)

/-- Shrink a largest dimension while avoiding all primes dividing either
of the other dimensions. The strict size bound controls the loss of rank. -/
theorem dimension_gap {s a b c : ℕ} (ha : gapBound s < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) :
    ∃ a' : ℕ, 0 < a' ∧ a' < a ∧ (s+1)*(a-a') < a ∧ Nat.Coprime a' b ∧ Nat.Coprime a' c := by
  let w := 2 * 4^(b*c).primeFactors.card
  have small : (s+1)*w < a := gap_width ha hb hc ba ca
  have wa : w < a :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left w (Nat.succ_pos s)) small
  obtain ⟨t,lo,hi,ok⟩ := Sieve.in_interval (S := (b*c).primeFactors)
    (fun _ h => Nat.prime_of_mem_primeFactors h) (a-1-w) (a-1) (show a-1-w+w ≤ a-1 by omega)
  refine ⟨t,by omega,by omega,lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : a-t ≤ w)) small,
    Nat.coprime_mul_iff_right.mp ?_⟩
  by_contra bad
  obtain ⟨p,hp,pt,pbc⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact ok p (Nat.mem_primeFactors.mpr ⟨hp,pbc,(Nat.mul_pos hb hc).ne'⟩) pt

end Rigidity.E3.PC
