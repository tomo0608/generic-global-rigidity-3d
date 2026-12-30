import Rigidity.Euclidean3.Complexity.Tensors.PolySplitDefs
import Rigidity.Euclidean3.Complexity.LinearAlgebra.SplitTensor

/-! The singleton tensor factor may be dropped when passing from
the uniform table layout to the partial evaluation of a pencil. -/
noncomputable section
open Finset Matrix
namespace Rigidity.E3.Poly

def tableSystem (r c a : ℕ) (B : Table) (A : Triple) :
    PC.System (Fin r) (Fin c) (Fin a) where
  base := toMatrix r c B
  coeff k l := toMatrix r c (A k l)

def tablePoint (a : ℕ) (d : TensorDims) (M : Triple) : PC.Point (Fin a) d :=
  fun k l => toMatrix (d k) (d k) (M k l)

def restEquiv (d : TensorDims) (k : Fin 3) :
    Block.TensorIndex (restDims d k) ≃ PC.Rest d k := by
  letI : Unique (Fin (restDims d k k)) := by rw [restDims_self]; infer_instance
  exact (PC.splitIndex (restDims d k) k).trans ((Equiv.prodUnique _ _).trans
    (Equiv.piCongrRight fun j => finCongr (restDims_of_ne d j.property)))

lemma restEquiv_val (d : TensorDims) (k : Fin 3) (u : Block.TensorIndex (restDims d k))
    (j : {j : Fin 3 // j ≠ k}) :
    (restEquiv d k u j).val = (u j.val).val := rfl

def restRows (r : ℕ) (d : TensorDims) (k : Fin 3) :
    Fin (r * restSize d k) ≃ Fin r × PC.Rest d k :=
  (tensorRows r (restDims d k)).trans (Equiv.prodCongr (Equiv.refl _) (restEquiv d k))

lemma restRows_apply (r : ℕ) (d : TensorDims) (k : Fin 3) (i : Fin (r * restSize d k)) :
    restRows r d k i = (i.divNat,restEquiv d k (tensorEquiv (restDims d k) i.modNat)) := rfl

lemma restSlot (d : TensorDims) {k j : Fin 3} (ne : j ≠ k) (U : Table)
    (u v : Block.TensorIndex (restDims d k)) :
    Block.embed j (toMatrix _ _ U) u v =
      PC.restEntry (d := d) k j (toMatrix _ _ U) (restEquiv d k u) (restEquiv d k v) := by
  have eq : (∀ t, t ≠ j → u t = v t) ↔
      ∀ s : {s : Fin 3 // s ≠ k}, s.val ≠ j → restEquiv d k u s = restEquiv d k v s := by
    constructor
    · intro h s hs
      apply Fin.ext
      rw [restEquiv_val, restEquiv_val, h s.val hs]
    intro h t ht
    by_cases e : t = k
    · subst t
      have one : Subsingleton (Fin (restDims d k k)) := by rw [restDims_self]; infer_instance
      exact one.elim _ _
    have vals := congrArg Fin.val (h ⟨t,e⟩ ht)
    rw [restEquiv_val, restEquiv_val] at vals
    exact Fin.ext vals
  simp only [Block.embed,of_apply,eq,PC.restEntry,dif_pos ne]
  rfl

lemma restEval (r c a : ℕ) (d : TensorDims) (k : Fin 3) (B : Table) (A M : Triple)
    (i : Fin r) (j : Fin c) (u v : Block.TensorIndex (restDims d k)) :
    (tableSystem r c a B A).eval (tablePoint a (restDims d k) (Function.update M k 0))
      (i,u) (j,v) =
    PC.splitBase (tableSystem r c a B A) (tablePoint a d M) k
      (i,restEquiv d k u) (j,restEquiv d k v) := by
  simp only [PC.System.eval, PC.splitBase, of_apply, Equiv.apply_eq_iff_eq]
  rw [← sum_erase_add _ _ (mem_univ k)]
  have zero : ∀ l : Fin a, Block.embed k
      (tablePoint a (restDims d k) (Function.update M k 0) k l) u v = 0 := by
    intro l
    simp [Block.embed,tablePoint,toMatrix]
  simp only [zero,mul_zero,sum_const_zero,add_zero]
  congr 1
  apply sum_congr rfl
  intro t ht
  have ne := (mem_erase.mp ht).1
  apply sum_congr rfl
  intro l _
  simp only [tablePoint,Function.update_of_ne ne,restSlot d ne]

end Rigidity.E3.Poly
