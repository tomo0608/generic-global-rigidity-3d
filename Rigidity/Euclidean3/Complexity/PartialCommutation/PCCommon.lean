import Rigidity.Euclidean3.Complexity.PartialCommutation.PCBounded
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSimultaneous

/-! Simultaneous attainment of normalized ranks. An axiswise
common multiple makes the padding loss zero for every member.
The finite intersection lemma then supplies a single substitution. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.PC

variable {α β ι κ : Type} {d D : Fin 3 → ℕ}

lemma volume_pos (pos : ∀ k, 0 < d k) : 0 < Block.volume d := by
  rw [Block.volume_eq]
  exact prod_pos fun k _ => pos k

lemma volume_multiple (dvd : ∀ k, d k ∣ D k) :
    (∏ k, D k / d k) * Block.volume d = Block.volume D := by
  rw [Block.volume_eq,Block.volume_eq,← prod_mul_distrib]
  exact prod_congr rfl fun k _ => Nat.div_mul_cancel (dvd k)

variable [Fintype α]

theorem pcRank_pad [Fintype ι] [Fintype κ] (S : System ι κ α) (M : Point α d)
    (pos : ∀ k, 0 < d k) (dvd : ∀ k, d k ∣ D k)
    (eq : (S.eval M).rank = S.pcRank * Block.volume d) :
    (S.eval (padPoint d D M)).rank = S.pcRank * Block.volume D := by
  apply le_antisymm ((S.pcRank_le (r := S.pcRank)).mp le_rfl _ _)
  have h := pad_rank S d D M pos
  rwa [eq,mul_left_comm,volume_multiple dvd] at h

theorem pcRank_common [Finite β] {I J : β → Type}
    [∀ b, Fintype (I b)] [∀ b, Fintype (J b)] (S : ∀ b, System (I b) (J b) α) :
    ∃ x : Input α, (∀ k, 0 < x.sizes k) ∧
      ∀ b, ((S b).eval x.data).rank = (S b).pcRank * Block.volume x.sizes := by
  letI := Fintype.ofFinite β
  choose w good _ eq using fun b => pcRank_attained (S b)
  let D (k : Fin 3) := ∏ b, (w b).sizes k
  have pos (k) : 0 < D k := prod_pos fun b _ => (good b).pos k
  have dvd (b k) : (w b).sizes k ∣ D k :=
    dvd_prod_of_mem (fun i => (w i).sizes k) (mem_univ b)
  have high (b) : ∃ M : Point α D, (S b).pcRank * Block.volume D ≤ ((S b).eval M).rank :=
    ⟨_,(pcRank_pad (S b) (w b).data (good b).pos (dvd b) (eq b)).ge⟩
  obtain ⟨N,h⟩ := simultaneous_rank S _ high
  exact ⟨⟨D,N⟩,pos,fun b =>
    le_antisymm (((S b).pcRank_le (r := (S b).pcRank)).mp le_rfl D N) (h b)⟩

end Rigidity.E3.PC
