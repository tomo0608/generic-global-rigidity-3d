import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicShift
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicRank
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicField
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {K ι κ : Type} [Field K] {d : ℕ} [NeZero d]

/-- A twisted circulant block determined by its diagonals. -/
def block (σ : K ≃+* K) (u : K) (f : Fin d → K) (i j : Fin d) :=
  (if i < j then u else 1) * σ^[i.val] (f (j-i))

lemma prev_val (i : Fin d) : (i-1).val + 1 = if i = 0 then d else i.val := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have h := Fin.val_add_one (i-1)
  rw [sub_add_cancel] at h
  split at h
  · next e =>
      have z : i = 0 := Fin.ext h
      rw [if_pos z,e,Fin.val_last]
  · rw [if_neg (show i ≠ 0 from fun z => by rw [z,Fin.val_zero] at h; omega)]
    exact h.symm

lemma shifted_weight (u : K) (i j : Fin d) :
    weight u i * (if i-1 < j-1 then u else 1) =
      (if i < j then u else 1) * weight u j := by
  have a := prev_val i
  have b := prev_val j
  unfold weight
  simp only [Fin.lt_def]
  simp only [Fin.ext_iff,Fin.val_zero] at a b ⊢
  split_ifs at * <;> simp only [mul_one,one_mul] <;> omega

lemma block_twist {σ : K ≃+* K} {u : K} (fixed : σ u = u) (period : σ^[d] = id)
    (f : Fin d → K) (i j : Fin d) :
    weight u i * σ (block σ u f (i-1) (j-1)) = block σ u f i j * weight u j := by
  have k : σ (σ^[(i-1).val] (f (j-i))) = σ^[i.val] (f (j-i)) := by
    rw [← iterate_succ_apply' σ,Nat.succ_eq_add_one,prev_val]
    split
    · next h => simp [h,period]
    rfl
  unfold block
  rw [map_mul,sub_sub_sub_cancel_right,k,apply_ite σ,fixed,map_one,
    ← mul_assoc,shifted_weight]
  ring

def cyclicMatrix (σ : K ≃+* K) (u : K) (f : ι → κ → Fin d → K) :
    Matrix (ι × Fin d) (κ × Fin d) K :=
  Matrix.of fun a b => block σ u (f a.1 b.1) a.2 b.2

lemma cyclic_twist {σ : K ≃+* K} {u : K} (fixed : σ u = u) (period : σ^[d] = id)
    (f : ι → κ → Fin d → K) : Twisted σ u (cyclicMatrix σ u f) :=
  fun a b => block_twist fixed period (f a b)

open RatFunc

theorem cyclic_dvd [Fintype ι] [Fintype κ] {ζ : K} [NeZero ζ]
    (hz : IsPrimitiveRoot ζ d) (f : ι → κ → Fin d → E K) :
    d ∣ (cyclicMatrix (τ ζ) X f).rank := by
  have period := iterate_τ_eq_id hz
  exact rank_dvd (τ ζ) RatFunc.intDegree (fun hx hy => RatFunc.intDegree_mul hx hy)
    (intDegree_τ ζ) X RatFunc.intDegree_X RatFunc.X_ne_zero _
    (shift (τ ζ) X) (shift_add _ _) (shift_smul _ _) (shift_pow (τ_X ζ) period)
    (cyclic_twist (τ_X ζ) period f).stable

end Rigidity.E3.PC
