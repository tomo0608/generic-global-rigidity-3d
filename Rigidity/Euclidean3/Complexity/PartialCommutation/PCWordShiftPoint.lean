import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordShiftWalk
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCInflate

/-! The shift index is an extra tensor factor on one axis. All
remaining axes keep the original coefficients and dimensions. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace Rigidity.E3.PC
variable {ι α : Type} {d : Fin 3 → ℕ}

def wordFactor (k : Fin 3) (w : List α) (j : Fin 3) :=
  if j = k then w.length+1 else 1

namespace WordShift

def state (k : Fin 3) (w : List α) :
    Fin (w.length+1) ≃ Block.TensorIndex (wordFactor k w) where
  toFun x j := ⟨if j = k then x.val else 0,by
    by_cases h : j = k <;> simp [wordFactor,h,x.isLt]⟩
  invFun u := ⟨(u k).val,by simpa [wordFactor] using (u k).isLt⟩
  left_inv x := Fin.ext (by simp)
  right_inv u := by
    funext j
    apply Fin.ext
    by_cases e : j = k
    · subst j; simp
    have b : (u j).val < 1 := by simpa [wordFactor,e] using (u j).isLt
    simp [e,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b)]

@[simp] lemma state_val (k : Fin 3) (w : List α) (x : Fin (w.length+1)) :
    (state k w x k).val = x.val := by simp [state]

lemma state_same (k : Fin 3) (w : List α) (x y : Fin (w.length+1)) :
    ∀ j, j ≠ k → state k w x j = state k w y j :=
  fun j ne => Fin.ext (by simp [state,ne])

def indexEquiv (ι : Type) (d : Fin 3 → ℕ) (k : Fin 3) (w : List α) :
    (ι × Block.TensorIndex d) × Fin (w.length+1) ≃
      ι × Block.TensorIndex (d * wordFactor k w) :=
  (Equiv.prodCongr (Equiv.refl _) (state k w)).trans (packEquiv _ _ _)

end WordShift

def wordIndex (k : Fin 3) (w : List α) (u : Block.TensorIndex d) (x : Fin (w.length+1)) :=
  pack u (WordShift.state k w x)

def wordShift (k : Fin 3) (M : Point α d) (w : List α) : Point α (d * wordFactor k w) :=
  fun j i => Matrix.of fun a b =>
    let x := finProdFinEquiv.symm (a : Fin (d j * wordFactor k w j))
    let y := finProdFinEquiv.symm (b : Fin (d j * wordFactor k w j))
    if j = k then
      if x.1 = y.1 then WordShift.entry w i x.2.val y.2.val else 0
    else if x.2 = y.2 then M j i x.1 y.1 else 0

namespace WordShift
variable (k : Fin 3) (M : Point α d) (w : List α)
  (u v : Block.TensorIndex d) (x y : Fin (w.length+1))

lemma main_embed (i : α) :
    Block.embed (d := d * wordFactor k w) k (wordShift k M w k i)
      (wordIndex k w u x) (wordIndex k w v y) =
      if u = v then entry w i x.val y.val else 0 := by
  simp only [Block.embed,of_apply,wordIndex,pack_off]
  simp only [and_iff_left (state_same k w x y),of_apply,
    wordShift,pack,Equiv.symm_apply_apply,if_true,state_val]
  by_cases h : u = v
  · subst v; simp
  rw [if_neg h]
  split_ifs with off atK
  · exact (h (funext fun j => by
      by_cases ne : j = k
      · subst j; exact atK
      exact off j ne)).elim
  all_goals rfl

lemma aux_embed {j : Fin 3} (ne : j ≠ k) (i : α) :
    Block.embed (d := d * wordFactor k w) j (wordShift k M w j i)
      (wordIndex k w u x) (wordIndex k w v y) =
      if x = y then Block.embed (d := d) j (M j i) u v else 0 := by
  have same : (∀ a, a ≠ j → state k w x a = state k w y a) ↔ x = y := by
    refine ⟨fun h => ?_,by rintro rfl; simp⟩
    have e := congrArg Fin.val (h k ne.symm)
    exact Fin.ext (by simpa using e)
  simp only [Block.embed,of_apply,wordIndex,pack_off]
  simp only [same,wordShift,pack,of_apply,
    Equiv.symm_apply_apply,if_neg ne,state_same k w x y j ne,if_true]
  by_cases h : x = y <;> simp [h]

lemma wordIndex_eq :
    wordIndex k w u x = wordIndex k w v y ↔ u = v ∧ x = y := by
  simp only [wordIndex,pack_eq,Equiv.apply_eq_iff_eq]

end WordShift
end Rigidity.E3.PC
