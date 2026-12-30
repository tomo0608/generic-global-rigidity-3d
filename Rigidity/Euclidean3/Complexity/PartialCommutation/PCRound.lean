import Rigidity.Euclidean3.Complexity.PartialCommutation.PCGraph
import Rigidity.Euclidean3.Complexity.LinearAlgebra.SplitTensor
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

variable (S : System ι κ α) (pos : ∀ k, 0 < d k)

def roundAt (k : Fin 3) (M : Point α d) : Point α d :=
  if h : 0 < d k then
    letI : NeZero (d k) := ⟨h.ne'⟩
    update M k (roundBlock (splitBase S M k) (splitCoeff S M k) (M k) univ.toList)
  else M

include pos in
theorem roundAt_spec (k : Fin 3) (M : Point α d) :
    ∃ r, (S.eval M).rank ≤ d k * r ∧ d k * r ≤ (S.eval (roundAt S k M)).rank := by
  letI : NeZero (d k) := ⟨(pos k).ne'⟩
  have e := split_rank S M k (M k)
  rw [update_eq_self] at e
  rw [e,roundAt,dif_pos (pos k),split_rank]
  exact roundBlock_spec _ _ _ _ (by simp)

def missing (M : Point α d) :=
  univ.filter fun k => ¬ d k ∣ (S.eval M).rank

def improve (M : Point α d) : Point α d :=
  if h : (missing S M).Nonempty then roundAt S ((missing S M).min' h) M else M

include pos in
lemma improve_spec (M : Point α d) :
    (S.eval M).rank < (S.eval (improve S M)).rank ∨
      (improve S M = M ∧ ∀ k, d k ∣ (S.eval M).rank) := by
  unfold improve
  split
  · next h =>
      left
      have ne := (mem_filter.mp (min'_mem (missing S M) h)).2
      obtain ⟨w,a,b⟩ := roundAt_spec S pos ((missing S M).min' h) M
      exact lt_of_lt_of_le (lt_of_le_of_ne a fun e => ne ⟨w,e⟩) b
  · next h =>
      refine .inr ⟨rfl,fun k => ?_⟩
      by_contra ne
      exact h ⟨k,mem_filter.mpr ⟨mem_univ k,ne⟩⟩

lemma all_dvd (cop : Pairwise fun i j => Nat.Coprime (d i) (d j))
    (each : ∀ k, d k ∣ r) : Block.volume d ∣ r := by
  rw [Block.volume_eq,Fin.prod_univ_three]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.coprime_mul_iff_left.mpr ⟨cop (show (0 : Fin 3) ≠ 2 by decide),cop (show (1 : Fin 3) ≠ 2 by decide)⟩)
    ((cop (show (0 : Fin 3) ≠ 1 by decide)).mul_dvd_of_dvd_of_dvd (each 0) (each 1)) (each 2)

include pos in
lemma improve_iterate (M : Point α d) (m : ℕ)
    (fuel : Fintype.card κ * Block.volume d ≤ (S.eval M).rank + m) :
    (S.eval M).rank ≤ (S.eval ((improve S)^[m] M)).rank ∧
    ∀ k, d k ∣ (S.eval ((improve S)^[m] M)).rank := by
  induction m generalizing M with
  | zero =>
    simp only [iterate_zero_apply]
    rcases improve_spec S pos M with lt|ok
    · have h := S.bounded_width d (improve S M)
      omega
    exact ⟨le_rfl,ok.2⟩
  | succ m ih =>
    rcases improve_spec S pos M with lt|⟨same,dvd⟩
    · rw [iterate_succ_apply]
      obtain ⟨h,k⟩ := ih (improve S M) (by omega)
      exact ⟨lt.le.trans h,k⟩
    rw [iterate_fixed same]
    exact ⟨le_rfl,dvd⟩

def roundTensor (M : Point α d) : Point α d :=
  (improve S)^[Fintype.card κ * Block.volume d] M

include pos in
theorem roundTensor_spec (cop : Pairwise fun i j => Nat.Coprime (d i) (d j)) (M : Point α d) :
    (S.eval M).rank ≤ (S.eval (roundTensor S M)).rank ∧
    Block.volume d ∣ (S.eval (roundTensor S M)).rank := by
  obtain ⟨h,k⟩ := improve_iterate S pos M (Fintype.card κ * Block.volume d) (by omega)
  exact ⟨h,all_dvd cop k⟩

include pos in
theorem roundTensor_step (cop : Pairwise fun i j => Nat.Coprime (d i) (d j))
    (M : Point α d) (h : r * Block.volume d < (S.eval M).rank) :
    (r+1) * Block.volume d ≤ (S.eval (roundTensor S M)).rank := by
  obtain ⟨le,w,eq⟩ := roundTensor_spec S pos cop M
  rw [mul_comm] at h
  rw [eq] at le ⊢
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left (h.trans_le le))

end Rigidity.E3.PC
