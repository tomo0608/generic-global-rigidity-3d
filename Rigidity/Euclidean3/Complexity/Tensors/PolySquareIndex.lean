import Rigidity.Euclidean3.Complexity.Tensors.PolySquareDefs

/-! Agreement of the flat output-state-input numbering with the sum
index used in the Schur-moment construction. -/
noncomputable section
open Matrix
namespace Rigidity.E3.Poly

def squareVal {m t n : ℕ} : Fin m ⊕ Fin t ⊕ Fin n → ℕ :=
  Sum.elim Fin.val (fun j => m + sumVal j)

lemma squareBlock_apply {α : Type} {t m n : ℕ}
    (Q : PC.System (Fin t ⊕ Fin m) (Fin t ⊕ Fin n) α) (k : Fin 3) (l : α) (U : Table)
    (h : ∀ i j, U (sumVal i) (sumVal j) = Q.coeff k l i j)
    (i j : Fin m ⊕ Fin t ⊕ Fin n) :
    squareBlock m t U (squareVal i) (squareVal j) = Q.square.coeff k l i j := by
  have a (i : Fin t) (j : Fin t) : U i j = Q.coeff k l (.inl i) (.inl j) :=
    h (.inl i) (.inl j)
  have b (i : Fin t) (j : Fin n) : U i (t+j) = Q.coeff k l (.inl i) (.inr j) :=
    h (.inl i) (.inr j)
  have c (i : Fin m) (j : Fin t) : U (t+i) j = Q.coeff k l (.inr i) (.inl j) :=
    h (.inr i) (.inl j)
  have e (i : Fin m) (j : Fin n) : U (t+i) (t+j) = Q.coeff k l (.inr i) (.inr j) :=
    h (.inr i) (.inr j)
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp [squareVal,squareBlock,PC.System.square,PC.System.schurA,PC.System.schurB,
      PC.System.schurC,PC.System.schurL,PC.System.direction,a,b,c,e]

variable (r c : ℕ) (B : Table)
abbrev SquareIx :=
  Fin (Fintype.card (Fin r) - (toMatrix r c B).rank) ⊕
    Fin (toMatrix r c B).rank ⊕ Fin (Fintype.card (Fin c) - (toMatrix r c B).rank)

lemma squareSize_eq :
    squareSize r c B = (Fintype.card (Fin r) - (toMatrix r c B).rank) +
      ((toMatrix r c B).rank + (Fintype.card (Fin c) - (toMatrix r c B).rank)) := by
  simp only [squareSize,prefixRank_eq,Fintype.card_fin]

def squareEquiv : SquareIx r c B ≃ Fin (squareSize r c B) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (sumEquiv (squareSize_eq r c B).symm)

theorem squareEquiv_val (i : SquareIx r c B) :
    (squareEquiv r c B i).val = squareVal i := by rcases i with i|i|i <;> rfl

@[simp] lemma squareEquiv_output (i : Fin (Fintype.card (Fin r) - (toMatrix r c B).rank)) :
    (squareEquiv r c B (.inl i)).val = i.val := rfl

@[simp] lemma squareEquiv_input (j : Fin (Fintype.card (Fin c) - (toMatrix r c B).rank)) :
    (squareEquiv r c B (.inr (.inr j))).val = r+j.val := by
  change (Fintype.card (Fin r) - (toMatrix r c B).rank) + ((toMatrix r c B).rank + j.val) = _
  rw [← Nat.add_assoc,Nat.sub_add_cancel (toMatrix r c B).rank_le_card_height,Fintype.card_fin]

theorem squareTriple_eq (a : ℕ) (A : Triple) (k : Fin 3) (l : Fin a) (i j : SquareIx r c B) :
    squareTriple r c B A k l (squareEquiv r c B i) (squareEquiv r c B j) =
      (normalizedSystem r c a B A).square.coeff k l i j := by
  rw [squareEquiv_val,squareEquiv_val]
  have eq := squareBlock_apply (normalizedSystem r c a B A) k l
    (normalizeTriple r c B A k l) (normalizedSystem_coeff r c a B A k l) i j
  simp only [squareTriple,prefixRank_eq]
  rw [← show Fintype.card (Fin r) - (toMatrix r c B).rank =
      r - (toMatrix r c B).rank by rw [Fintype.card_fin]]
  exact eq

end Rigidity.E3.Poly
