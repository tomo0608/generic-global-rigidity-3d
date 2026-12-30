import Rigidity.Euclidean3.Complexity.PartialCommutation.PCNormal
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSchur
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCInteger
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable {μ : Type} [Fintype μ] [DecidableEq ι]
  (T : System (ι ⊕ μ) (ι ⊕ κ) α)

def System.cutoff (_T : System (ι ⊕ μ) (ι ⊕ κ) α) : ℕ := Fintype.card ι *
  gapBound (Fintype.card (ι ⊕ μ) + Fintype.card (ι ⊕ κ)) ^ 3

def System.detects (M : Point α d) : Prop :=
  T.schurC.eval M ≠ 0 ∨ ∃ j < T.cutoff,
    T.schurB.eval M * (T.schurL.eval M)^j * T.schurA.eval M ≠ 0

omit [Fintype α] in
lemma scale_one (M : Point α d) : scalePoint 1 M = M := by
  funext k i
  exact one_smul ℚ _

theorem System.detects_of_gain (h : T.base = fromBlocks 1 0 0 0)
    (gain : Fintype.card ι < T.pcRank) :
    ∃ x : Input α, Small (Fintype.card (ι ⊕ μ) + Fintype.card (ι ⊕ κ)) x ∧
      BoundedEntries x.data (Fintype.card (ι ⊕ κ) * Block.volume x.sizes) ∧ T.detects x.data := by
  obtain ⟨x,g,s,eq,b⟩ := pcRank_integer T
  refine ⟨x,s,b,?_⟩
  have above : Fintype.card (ι × Block.TensorIndex x.sizes) < (T.eval x.data).rank := by
    rw [Fintype.card_prod,eq]
    exact (Nat.mul_lt_mul_right (volume_pos g.pos)).mpr gain
  have h1 := T.normal_rank h x.data 1
  rw [scale_one] at h1
  rw [h1] at above
  rcases (schur_rank_iff (T.schurL.eval x.data) (T.schurA.eval x.data)
      (T.schurB.eval x.data) (T.schurC.eval x.data)).mp ⟨1,above⟩ with nz|⟨j,hj,nz⟩
  · exact Or.inl nz
  rw [Fintype.card_prod] at hj
  exact Or.inr ⟨j,hj.trans_le (Nat.mul_le_mul_left _ s.volume_le),nz⟩


def System.bestScale (M : Point α d) : ℕ :=
  (bestThrough (fun m => (T.eval (scalePoint (m : ℚ) M)).rank)
    (Fintype.card (ι ⊕ κ) * Block.volume d)).1

theorem System.gain_of_detects (h : T.base = fromBlocks 1 0 0 0)
    {M : Point α d} (found : T.detects M) :
    T.bestScale M ≤ Fintype.card (ι ⊕ κ) * Block.volume d ∧
    Fintype.card ι * Block.volume d < (T.eval (scalePoint (T.bestScale M : ℚ) M)).rank := by
  have hit := (schur_grid_iff (T.schurL.eval M) (T.schurA.eval M)
      (T.schurB.eval M) (T.schurC.eval M)).mpr (by
    rcases found with c|⟨j,_,nz⟩
    · exact Or.inl c
    exact Or.inr ((schur_all _ _ _).mp ⟨j,nz⟩))
  obtain ⟨m,b,inc⟩ := hit
  rw [← T.normal_rank h,Fintype.card_prod] at inc
  rw [Fintype.card_prod,Fintype.card_prod,← Nat.add_mul,← Fintype.card_sum] at b
  obtain ⟨le,eq,maximal⟩ := bestThrough_spec
    (fun m => (T.eval (scalePoint (m : ℚ) M)).rank) (Fintype.card (ι ⊕ κ) * Block.volume d)
  exact ⟨le,inc.trans_le ((maximal m b).trans_eq eq)⟩

theorem System.normal_gain_iff (h : T.base = fromBlocks 1 0 0 0) :
    Fintype.card ι < T.pcRank ↔ ∃ x : Input α, T.detects x.data := by
  constructor
  · intro hr
    obtain ⟨x,_,_,det⟩ := T.detects_of_gain h hr
    exact ⟨x,det⟩
  rintro ⟨x,det⟩
  exact T.lt_pcRank.mpr ⟨_,_,(T.gain_of_detects h det).2⟩

end Rigidity.E3.PC
