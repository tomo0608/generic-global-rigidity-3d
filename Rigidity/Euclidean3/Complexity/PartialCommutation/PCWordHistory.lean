import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordEval
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}


variable {δ : Type} [Fintype δ] {t : ℕ}

abbrev History (ι δ : Type) (t : ℕ) := (Fin (t+1) × ι) × δ → ℚ

def stepVec (A : Matrix (ι × δ) (ι × δ) ℚ) :
    (ι × δ → ℚ) →ₗ[ℚ] (ι × δ → ℚ) where
  toFun v := v ᵥ* A
  map_add' v w := Matrix.add_vecMul _ _ _
  map_smul' c v := by
    ext i
    simp [Matrix.vecMul,dotProduct,Finset.mul_sum,mul_assoc]

def readVec (j : ℕ) : History ι δ t →ₗ[ℚ] (ι × δ → ℚ) where
  toFun v c := if h : j ≤ t then v ((⟨j,Nat.lt_succ_of_le h⟩,c.1),c.2) else 0
  map_add' v w := by ext i; by_cases h : j ≤ t <;> simp [h]
  map_smul' c v := by ext i; by_cases h : j ≤ t <;> simp [h]

variable (R X : Matrix (ι × δ) (ι × δ) ℚ)

def extendAux : ℕ → History ι δ t →ₗ[ℚ] (ι × δ → ℚ)
  | 0 => 0
  | n+1 => (stepVec R).comp (extendAux n) + (stepVec X).comp (readVec n)

def extendVec : History ι δ t →ₗ[ℚ] History ι δ t :=
  LinearMap.pi fun c => (LinearMap.proj (c.1.2,c.2)).comp (extendAux R X c.1.1.val)

variable [DecidableEq ι] (S : System ι ι α) (k : Fin 3) (M : Point α d) (t : ℕ) (a : ι)

def System.history (w : List α) (u : Block.TensorIndex d) :
    History ι (Block.TensorIndex d) t :=
  fun c => S.word k M c.1.1.val w (a,u) (c.1.2,c.2)

theorem System.history_rec (w : List α) (u : Block.TensorIndex d) (i : α)
    (j : ℕ) (h : j ≤ t) :
    extendAux ((S.erase k).eval M) (S.letter k d i) j (S.history k M t a w u) =
      (S.word k M j (i :: w)).row (a,u) := by
  induction j with
  | zero => ext; simp [extendAux,word,wordCoeff]
  | succ j ih =>
    rw [extendAux,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,ih (by omega)]
    have e : readVec j (S.history k M t a w u) = (S.word k M j w).row (a,u) := by
      ext c
      simp [readVec,history,show j ≤ t by omega]
    rw [e]
    ext c
    simp only [stepVec,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,word,wordCoeff,
      Matrix.row,Matrix.add_apply,Matrix.mul_apply,vecMul,dotProduct,Matrix.col]

theorem System.history_cons (w : List α) (u : Block.TensorIndex d) (i : α) :
    S.history k M t a (i :: w) u =
      extendVec ((S.erase k).eval M) (S.letter k d i) (S.history k M t a w u) := by
  funext c
  exact (congrFun (S.history_rec k M t a w u i c.1.1.val (Nat.le_of_lt_succ c.1.1.isLt))
    (c.1.2,c.2)).symm

end Rigidity.E3.PC
