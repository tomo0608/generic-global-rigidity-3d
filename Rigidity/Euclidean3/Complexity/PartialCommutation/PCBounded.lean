import Rigidity.Euclidean3.Complexity.PartialCommutation.PCReduce
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

variable (S : System ι κ α)

/-- Turn a strict improvement, however small, into a full unit increase,
then reduce the factor sizes back to the polynomial threshold. -/
def boost (M : Point α d) (r : ℕ) : Input α :=
  let D := shape d r
  let y : Input α := ⟨D,roundTensor S (padPoint d D M)⟩
  (stepDown S)^[Block.volume D] y

omit [Fintype ι] in
lemma positive_sizes {M : Point α d}
    (h : r * Block.volume d < (S.eval M).rank) : ∀ k, 0 < d k := by
  intro k
  by_contra! z
  have t := S.bounded_width d M
  have b : Block.volume d = 0 := by
    rw [Block.volume_eq]
    exact prod_eq_zero (mem_univ k) (Nat.eq_zero_of_le_zero z)
  rw [b,mul_zero] at t
  omega

theorem boost_spec {M : Point α d} (h : r * Block.volume d < (S.eval M).rank) :
    Good S (r+1) (boost S M r) ∧
    Small (Fintype.card ι + Fintype.card κ) (boost S M r) := by
  have pos := positive_sizes S h
  let D := shape d r
  have gain := (shape_density pos h).trans_le (pad_rank S d D M pos)
  let y : Input α := ⟨D,roundTensor S (padPoint d D M)⟩
  have g : Good S (r+1) y := ⟨shape_pos d r,shape_coprime d r,
    roundTensor_step S (shape_pos d r) (shape_coprime d r) _ gain⟩
  exact shrink_spec S g _ le_rfl

def zeroPoint (α : Type) : Input α := ⟨fun _ => 1, fun _ _ => 0⟩

theorem start :
    Good S 0 (zeroPoint α) ∧ Small (Fintype.card ι + Fintype.card κ) (zeroPoint α) := by
  refine ⟨⟨fun _ => Nat.one_pos,fun _ _ _ => ?_,by rw [zero_mul]; exact Nat.zero_le _⟩,?_⟩
  · exact Nat.coprime_one_left _
  intro j
  change 1 ≤ 4 * 256^128 * (Fintype.card ι + Fintype.card κ + 1)^2
  exact Nat.succ_le_of_lt (by positivity)

theorem pcRank_attained :
    ∃ x : Input α, Good S S.pcRank x ∧ Small (Fintype.card ι + Fintype.card κ) x ∧
      (S.eval x.data).rank = S.pcRank * Block.volume x.sizes := by
  have b := (S.pcRank_le (r := S.pcRank)).mp le_rfl
  suffices ∃ x : Input α, Good S S.pcRank x ∧ Small (Fintype.card ι + Fintype.card κ) x by
    obtain ⟨x,h,m⟩ := this
    exact ⟨x,h,m,le_antisymm (b _ _) h.high⟩
  cases h : S.pcRank with
  | zero => exact ⟨_,start S⟩
  | succ k =>
    obtain ⟨d,M,inc⟩ := S.lt_pcRank.mp (show k < S.pcRank by omega)
    exact ⟨_,boost_spec S inc⟩

end Rigidity.E3.PC
