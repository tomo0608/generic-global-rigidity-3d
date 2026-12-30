import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSystem
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicRational
import Rigidity.Euclidean3.Complexity.LinearAlgebra.TensorSlots

/-! Isolating one tensor factor of a three-class pencil as the block
variable of a single affine blow-up. The reindexing is valid even
when a tensor factor is empty. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.PC

abbrev Rest (d : Fin 3 → ℕ) (k : Fin 3) :=
  (j : {j : Fin 3 // j ≠ k}) → Fin (d j.val)

def splitIndex (d : Fin 3 → ℕ) (k : Fin 3) :
    Block.TensorIndex d ≃ Rest d k × Fin (d k) :=
  (Equiv.piSplitAt k (fun j => Fin (d j))).trans (Equiv.prodComm _ _)

theorem rest_card (d : Fin 3 → ℕ) (k : Fin 3) :
    Fintype.card (Rest d k) * d k = Fintype.card (Block.TensorIndex d) := by
  simpa using (Fintype.card_congr (splitIndex d k)).symm

def splitRows (ι : Type) (d : Fin 3 → ℕ) (k : Fin 3) :
    ι × Block.TensorIndex d ≃ (ι × Rest d k) × Fin (d k) :=
  (Equiv.prodCongr (Equiv.refl ι) (splitIndex d k)).trans (Equiv.prodAssoc _ _ _).symm

variable {ι κ α : Type} {d : Fin 3 → ℕ}

def omitIndex (k : Fin 3) (u : Block.TensorIndex d) : Rest d k := fun j => u j.val

lemma omitIndex_eq (k : Fin 3) (u v : Block.TensorIndex d) :
    omitIndex k u = omitIndex k v ↔ ∀ j, j ≠ k → u j = v j :=
  ⟨fun h j ne => congrFun h ⟨j,ne⟩, fun h => funext fun j => h _ j.property⟩

lemma fullIndex_eq (k : Fin 3) (u v : Block.TensorIndex d) :
    u = v ↔ u k = v k ∧ omitIndex k u = omitIndex k v := by
  rw [omitIndex_eq]
  refine ⟨by rintro rfl; simp,fun h => funext fun j => ?_⟩
  by_cases ne : j = k
  · subst j; exact h.1
  exact h.2 _ ne

def restEntry (k j : Fin 3) (L : Matrix (Fin (d j)) (Fin (d j)) ℚ) (u v : Rest d k) : ℚ :=
  if h : j ≠ k then
    if ∀ a : {a : Fin 3 // a ≠ k}, a.val ≠ j → u a = v a then
      L (u ⟨j,h⟩) (v ⟨j,h⟩)
    else 0
  else 0

lemma embed_rest {k j : Fin 3} (h : j ≠ k) (L : Matrix (Fin (d j)) (Fin (d j)) ℚ)
    (u v : Block.TensorIndex d) :
    Block.embed j L u v = if u k = v k then
      restEntry k j L (omitIndex k u) (omitIndex k v) else 0 := by
  have eq : (∀ a, a ≠ j → u a = v a) ↔
      u k = v k ∧ ∀ a : {a : Fin 3 // a ≠ k}, a.val ≠ j → u a.val = v a.val := by
    refine ⟨fun m => ⟨m _ h.symm,fun a ne => m _ ne⟩,fun m a ne => ?_⟩
    by_cases e : a = k
    · subst a; exact m.1
    exact m.2 ⟨a,e⟩ ne
  simp only [Block.embed,Matrix.of_apply,eq,restEntry,dif_pos h,omitIndex]
  by_cases t : u k = v k <;> simp [t]

variable [Fintype α] (S : System ι κ α) (M : Point α d) (k : Fin 3)

def splitBase : Matrix (ι × Rest d k) (κ × Rest d k) ℚ :=
  .of fun a b => (if a.2 = b.2 then S.base a.1 b.1 else 0) +
    ∑ j ∈ univ.erase k, ∑ i, S.coeff j i a.1 b.1 * restEntry k j (M j i) a.2 b.2

def splitCoeff (S : System ι κ α) (_M : Point α d) (k : Fin 3) (i : α) :
    Matrix (ι × Rest d k) (κ × Rest d k) ℚ :=
  .of fun a b => if a.2 = b.2 then S.coeff k i a.1 b.1 else 0

variable (N : α → Matrix (Fin (d k)) (Fin (d k)) ℚ)

lemma split_other (a : ι) (b : κ) (u v : Block.TensorIndex d) :
    (∑ j ∈ univ.erase k, ∑ i, S.coeff j i a b *
      Block.embed (d := d) j (Function.update M k N j i) u v) =
    if u k = v k then
      ∑ j ∈ univ.erase k, ∑ i, S.coeff j i a b *
        restEntry k j (M j i) (omitIndex k u) (omitIndex k v)
    else 0 := by
  by_cases e : u k = v k
  · rw [if_pos e]
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    rw [Function.update_of_ne ne]
    apply sum_congr rfl
    intro i _
    rw [embed_rest ne,if_pos e]
  rw [if_neg e]
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro i _
  rw [embed_rest (mem_erase.mp hj).1,if_neg e,mul_zero]

theorem split_eval :
    S.eval (Function.update M k N) =
      (blow (splitBase S M k) (splitCoeff S M k) N).submatrix
        (splitRows ι d k) (splitRows κ d k) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  change (if u = v then S.base a b else 0) +
    (∑ j, ∑ i, S.coeff j i a b * Block.embed (d := d) j (Function.update M k N j i) u v) =
    (if u k = v k then splitBase S M k (a,omitIndex k u) (b,omitIndex k v) else 0) +
      ∑ i, splitCoeff S M k i (a,omitIndex k u) (b,omitIndex k v) * N i (u k) (v k)
  rw [← sum_erase_add _ _ (mem_univ k),split_other S M k N,Function.update_self,← add_assoc]
  congr 1
  · simp only [fullIndex_eq k u v]
    by_cases eq : u k = v k <;> simp [splitBase,eq]
  apply sum_congr rfl
  intro i _
  by_cases eq : omitIndex k u = omitIndex k v <;>
    simp [Block.embed,splitCoeff,← omitIndex_eq,eq]

theorem split_rank [Fintype κ] :
    (S.eval (Function.update M k N)).rank =
      (blow (splitBase S M k) (splitCoeff S M k) N).rank := by
  rw [split_eval,Matrix.rank_submatrix]

end Rigidity.E3.PC
