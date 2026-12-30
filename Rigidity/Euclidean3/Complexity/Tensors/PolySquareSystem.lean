import Rigidity.Euclidean3.Complexity.Tensors.PolySquareIndex

/-! Reindexing a square system preserves all its power tests. -/
noncomputable section
open Matrix
namespace Rigidity.E3.Poly

section Reindex
variable {ι κ α : Type}

def pullSquare (T : PC.System κ κ α) (e : ι ≃ κ) : PC.System ι ι α where
  base := T.base.submatrix e e
  coeff k l := (T.coeff k l).submatrix e e

theorem pullSquare_supported (T : PC.System κ κ α) (e : ι ≃ κ) {J : Finset (Fin 3)}
    (h : (pullSquare T e).Supported J) : T.Supported J := by
  intro k hk l
  ext i j
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  exact congrArg (fun X => X a b) (h k hk l)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype α]

theorem pullSquare_powerHit (T : PC.System κ κ α) (e : ι ≃ κ)
    (t : ℕ) (a b : ι) (y : PC.Input α) :
    (pullSquare T e).PowerHit t a b y ↔ T.PowerHit t (e a) (e b) y := by
  let f := Equiv.prodCongr e (Equiv.refl (Block.TensorIndex y.sizes))
  have one : (pullSquare T e).eval y.data = (T.eval y.data).submatrix f f := by
    ext ⟨i,u⟩ ⟨j,v⟩
    rfl
  have eq : ((pullSquare T e).eval y.data)^t = ((T.eval y.data)^t).submatrix f f := by
    induction t with
    | zero => rw [pow_zero,pow_zero,submatrix_one_equiv]
    | succ t ih => rw [pow_succ,pow_succ,ih,one,submatrix_mul_equiv]
  rw [PC.System.PowerHit,eq]
  rfl

end Reindex
variable (r c a : ℕ) (B : Table) (A : Triple)

theorem square_system :
    pullSquare (tableSystem (squareSize r c B) (squareSize r c B) a 0 (squareTriple r c B A))
      (squareEquiv r c B) = (normalizedSystem r c a B A).square := by
  let T := tableSystem (squareSize r c B) (squareSize r c B) a 0 (squareTriple r c B A)
  let e := squareEquiv r c B
  have coeff : (fun k l => (T.coeff k l).submatrix e e) =
      (normalizedSystem r c a B A).square.coeff := by
    funext k l
    ext i j
    exact squareTriple_eq r c B a A k l i j
  have base : T.base.submatrix e e = (normalizedSystem r c a B A).square.base := by
    ext i j
    rfl
  change pullSquare T e = _
  unfold pullSquare
  rw [base,coeff]

theorem square_supported {J : Finset (Fin 3)} (h : (normalizedSystem r c a B A).Supported J) :
    (tableSystem (squareSize r c B) (squareSize r c B) a 0 (squareTriple r c B A)).Supported J := by
  apply pullSquare_supported _ (squareEquiv r c B)
  rw [square_system]
  exact PC.System.square_supported _ h

theorem normalizedSystem_supported {J : Finset (Fin 3)}
    (h : (tableSystem r c a B A).Supported J) : (normalizedSystem r c a B A).Supported J := by
  intro k hk l
  simp only [normalizedSystem,PC.System.transform,h k hk,Matrix.mul_zero,Matrix.zero_mul]

theorem square_powerHit (t : ℕ) (i j : SquareIx r c B) (y : PC.Input (Fin a)) :
    (normalizedSystem r c a B A).square.PowerHit t i j y ↔
      (tableSystem (squareSize r c B) (squareSize r c B) a 0 (squareTriple r c B A)).PowerHit t
        (squareEquiv r c B i) (squareEquiv r c B j) y := by
  rw [← square_system]
  exact pullSquare_powerHit _ _ _ _ _ _

end Rigidity.E3.Poly
