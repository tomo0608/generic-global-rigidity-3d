import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRound
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCCompress
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCShape
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCPad
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

/-- A state of the dimension reduction algorithm. -/
structure Input (α : Type) where
  sizes : Fin 3 → ℕ
  data : Point α sizes

def largest (d : Fin 3 → ℕ) : Fin 3 :=
  if d 0 ≤ d 1 then (if d 1 ≤ d 2 then 2 else 1)
  else (if d 0 ≤ d 2 then 2 else 0)

lemma le_largest (d : Fin 3 → ℕ) (i : Fin 3) : d i ≤ d (largest d) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by decide +revert
  rcases h with rfl|rfl|rfl <;> unfold largest <;> split_ifs <;> omega

variable (S : System ι κ α)

def stepDown (x : Input α) : Input α :=
  let k := largest x.sizes
  if gapBound (Fintype.card ι + Fintype.card κ) < x.sizes k then
    if h : decreaseAt x.sizes k ≤ x.sizes then
      ⟨_,roundTensor S (compress h x.data)⟩
    else x
  else x

structure Good (r : ℕ) (x : Input α) : Prop where
  pos : ∀ j, 0 < x.sizes j
  cop : Pairwise fun i j => Nat.Coprime (x.sizes i) (x.sizes j)
  high : r * Block.volume x.sizes ≤ (S.eval x.data).rank

def Small (s : ℕ) (x : Input α) : Prop := ∀ j, x.sizes j ≤ gapBound s

lemma stepDown_spec {x : Input α} (g : Good S (r+1) x) :
    Good S (r+1) (stepDown S x) ∧
    (Block.volume (stepDown S x).sizes < Block.volume x.sizes ∨
      (stepDown S x = x ∧ Small (Fintype.card ι + Fintype.card κ) x)) := by
  let k := largest x.sizes
  by_cases h : gapBound (Fintype.card ι + Fintype.card κ) < x.sizes k
  · obtain ⟨le,p,c,same,cost,_,lt⟩ := decreaseAt_spec k g.pos g.cop h (le_largest x.sizes)
    have high := compress_keep S le x.data k g.pos same cost (Nat.succ_pos _) g.high
    have h' : stepDown S x = ⟨_,roundTensor S (compress le x.data)⟩ := by
      simp only [stepDown,show largest x.sizes = k from rfl,if_pos h,dif_pos le]
      rfl
    rw [h']
    exact ⟨⟨p,c,roundTensor_step S p c _ high⟩,.inl lt⟩
  have e : stepDown S x = x := by
    simp only [stepDown,show largest x.sizes = k from rfl,if_neg h]
  rw [e]
  exact ⟨g,.inr ⟨rfl,fun j => (le_largest _ j).trans (not_lt.mp h)⟩⟩

lemma shrink_spec {x : Input α} (g : Good S (r+1) x) (m : ℕ) (fuel : Block.volume x.sizes ≤ m) :
    Good S (r+1) ((stepDown S)^[m] x) ∧
    Small (Fintype.card ι + Fintype.card κ) ((stepDown S)^[m] x) := by
  induction m generalizing x with
  | zero =>
    have v : 0 < Block.volume x.sizes := by
      rw [Block.volume_eq]
      exact prod_pos fun i _ => g.pos i
    omega
  | succ m ih =>
    obtain ⟨g',lt|⟨eq,ok⟩⟩ := stepDown_spec S g
    · rw [iterate_succ_apply]
      exact ih g' (by omega)
    rw [iterate_fixed eq]
    exact ⟨g,ok⟩

end Rigidity.E3.PC
