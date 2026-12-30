import Rigidity.Euclidean3.Complexity.PartialCommutation.PCGain
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPivot
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

variable (S : System ι κ α)

def System.normalized : System (PivotRows S.base) (PivotCols S.base) α :=
  S.transform (pivot S.base).left (pivot S.base).right

omit [Fintype α] in
lemma System.normalized_base : S.normalized.base = fromBlocks 1 0 0 0 :=
  (pivot S.base).normal

theorem System.normalized_rank (M : Point α d) :
    (S.normalized.eval M).rank = (S.eval M).rank :=
  S.transform_rank _ _ _ _ (pivot S.base).inv_mul_left (pivot S.base).right_mul_inv M

theorem System.normalized_pcRank : S.normalized.pcRank = S.pcRank := by
  apply le_antisymm
  · rw [System.pcRank_le]
    intro d M
    rw [S.normalized_rank]
    exact (S.pcRank_le (r := S.pcRank)).mp le_rfl _ _
  rw [System.pcRank_le]
  intro d M
  rw [← S.normalized_rank]
  exact (S.normalized.pcRank_le (r := S.normalized.pcRank)).mp le_rfl _ _

def System.probe (M : Point α d) := (S.inflate M).normalized

theorem System.probe_iff (M : Point α d) (pos : ∀ k, 0 < d k)
    (eq : (S.eval M).rank = r * Block.volume d) :
    r < S.pcRank ↔ ∃ x : Input (ExpandedVar α d), (S.probe M).detects x.data := by
  rw [S.gain_iff M pos eq,← (S.inflate M).normalized_pcRank]
  have h := (S.probe M).normal_gain_iff (S.inflate M).normalized_base
  rw [Fintype.card_fin] at h
  exact h

def System.liftHit (M : Point α d) (x : Input (ExpandedVar α d)) :
    Point α (d * x.sizes) :=
  joinPoint M (scalePoint ((S.probe M).bestScale x.data : ℚ) x.data)

theorem System.liftHit_rank (M : Point α d) (eq : (S.eval M).rank = r * Block.volume d)
    {x : Input (ExpandedVar α d)} (hit : (S.probe M).detects x.data) :
    r * Block.volume (d * x.sizes) < (S.eval (S.liftHit M x)).rank := by
  have high := ((S.probe M).gain_of_detects (S.inflate M).normalized_base hit).2
  unfold probe at high
  rw [Fintype.card_fin,System.normalized_rank,System.inflate_rank] at high
  rw [volume_product,← mul_assoc,← eq]
  exact high

def System.advance (r : ℕ) (M : Point α d) (x : Input (ExpandedVar α d)) : Input α :=
  boost S (S.liftHit M x) r

theorem System.advance_spec (M : Point α d) (eq : (S.eval M).rank = r * Block.volume d)
    {x : Input (ExpandedVar α d)} (hit : (S.probe M).detects x.data) :
    Good S (r+1) (S.advance r M x) ∧
    Small (Fintype.card ι + Fintype.card κ) (S.advance r M x) :=
  boost_spec S (S.liftHit_rank M eq hit)

end Rigidity.E3.PC
