import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRankLoop
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordShiftWalk

/-! Reading a family of word coefficients from one power of a pencil.
Each word has its own chain of states. The removed class contributes
constant transitions and the other classes retain the current state. -/
noncomputable section
open Matrix Finset
open scoped Classical Kronecker
namespace Rigidity.E3.PC
variable {ι α β : Type} {d : Fin 3 → ℕ}

abbrev WalkIx (ι : Type) (words : β → List α) :=
  Σ r : β, ι × Fin ((words r).length+1)

def walkStart (words : β → List α) (a : ι) (r : β) : WalkIx ι words :=
  ⟨r,a,Fin.last _⟩

def walkExit [DecidableEq ι] (words : β → List α) : Matrix (WalkIx ι words) ι ℚ :=
  .of fun a b => if a.2.1 = b ∧ a.2.2 = 0 then 1 else 0

def walkEquiv (ι : Type) (words : β → List α) (d : Fin 3 → ℕ) :
    WalkIx (ι × Block.TensorIndex d) words ≃ WalkIx ι words × Block.TensorIndex d where
  toFun a := (⟨a.1,a.2.1.1,a.2.2⟩,a.2.1.2)
  invFun a := ⟨a.1.1,(a.1.2.1,a.2),a.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq β] (S : System ι ι α) (k : Fin 3) (words : β → List α)

def System.walks : System (WalkIx ι words) (WalkIx ι words) α where
  base := blockDiagonal' fun r => WordShift.walk S.base (S.coeff k) (words r)
  coeff j i := blockDiagonal' fun r =>
    Matrix.of fun a b : ι × Fin ((words r).length+1) =>
      if a.2 = b.2 then (S.erase k).coeff j i a.1 b.1 else 0

theorem System.walks_supported {J : Finset (Fin 3)} (h : S.Supported J) :
    (S.walks k words).Supported (J.erase k) := by
  intro j hj i
  have z : (S.erase k).coeff j i = 0 := by
    by_cases e : j = k
    · simp [System.erase,e]
    simp [System.erase,e,h j (fun m => hj (mem_erase.mpr ⟨e,m⟩)) i]
  simp [System.walks,z,Matrix.blockDiagonal'_apply]
  exact blockDiagonal'_zero

lemma System.walks_other (M : Point α d) {r s : β} (ne : r ≠ s)
    (a : ι × Fin ((words r).length+1)) (b : ι × Fin ((words s).length+1))
    (u v : Block.TensorIndex d) :
    (S.walks k words).eval M (⟨r,a⟩,u) (⟨s,b⟩,v) = 0 := by
  simp [System.eval,System.walks,blockDiagonal'_apply_ne _ _ _ ne]

lemma System.walks_same (M : Point α d) (r : β) (a b : ι)
    (x y : Fin ((words r).length+1)) (u v : Block.TensorIndex d) :
    (S.walks k words).eval M (⟨r,a,x⟩,u) (⟨r,b,y⟩,v) =
      WordShift.walk ((S.erase k).eval M) (S.letter k d) (words r) ((a,u),x) ((b,v),y) := by
  simp only [System.eval,System.walks,of_apply,blockDiagonal'_apply_eq,
    WordShift.walk,System.letter,kroneckerMap_apply,unitTensor,Matrix.one_apply]
  by_cases e : x = y <;> by_cases f : u = v <;>
    simp [e,f,System.erase,add_assoc,add_left_comm,add_comm]

theorem System.walks_eval (M : Point α d) :
    ((S.walks k words).eval M).submatrix (walkEquiv ι words d) (walkEquiv ι words d) =
      blockDiagonal' (fun r => WordShift.walk ((S.erase k).eval M) (S.letter k d) (words r)) := by
  ext ⟨r,⟨a,u⟩,x⟩ ⟨s,⟨b,v⟩,y⟩
  by_cases e : r = s
  · subst s
    rw [blockDiagonal'_apply_eq]
    exact S.walks_same k words M r a b x y u v
  rw [blockDiagonal'_apply_ne _ _ _ e]
  exact S.walks_other k words M e (a,x) (b,y) u v

variable [Fintype ι] [DecidableEq ι] [Fintype β]

theorem System.walks_power_blocks (M : Point α d) (t : ℕ) :
    ((S.walks k words).eval M ^ t).submatrix (walkEquiv ι words d) (walkEquiv ι words d) =
      blockDiagonal' (fun r =>
        WordShift.walk ((S.erase k).eval M) (S.letter k d) (words r) ^ t) := by
  let e := walkEquiv ι words d
  let W := (S.walks k words).eval M
  have h : (W ^ t).submatrix e e = W.submatrix e e ^ t :=
    map_pow (Matrix.reindexAlgEquiv ℚ ℚ e.symm) W t
  rw [h]
  unfold W e
  rw [S.walks_eval,← blockDiagonal'_pow]
  congr 1

theorem System.walks_pow (M : Point α d) (t : ℕ) (a b : ι) (r : β)
    (u v : Block.TensorIndex d) :
    (((S.walks k words).eval M)^t * (walkExit (ι := ι) words ⊗ₖ unitTensor d))
      (walkStart words a r,u) (b,v) =
    S.word k M t (words r) (a,u) (b,v) := by
  let W := (S.walks k words).eval M ^ t
  have hb := S.walks_power_blocks k words M t
  rw [Matrix.mul_apply,sum_eq_single_of_mem (⟨r,b,0⟩,v) (mem_univ _)]
  · have a1 : W (walkStart words a r,u) (⟨r,b,0⟩,v) =
        S.word k M t (words r) (a,u) (b,v) := by
      change (W.submatrix (walkEquiv ι words d) (walkEquiv ι words d))
        ⟨r,(a,u),Fin.last _⟩ ⟨r,(b,v),0⟩ = _
      rw [hb,blockDiagonal'_apply_eq,WordShift.walk_pow]
      simp [System.word]
    change W (walkStart words a r,u) (⟨r,b,0⟩,v) * _ = _
    rw [a1]
    simp [walkExit,unitTensor,one_apply]
  rintro ⟨⟨s,c,y⟩,z⟩ _ ne
  by_cases rs : r = s
  · subst s
    by_cases cb : c = b
    · subst c
      by_cases yz : y = 0
      · subst y
        have neq : z ≠ v := by rintro rfl; exact ne rfl
        simp [unitTensor,one_apply,neq]
      simp [walkExit,yz]
    simp [walkExit,cb]
  have zero : W (walkStart words a r,u) (⟨s,c,y⟩,z) = 0 := by
    change (W.submatrix (walkEquiv ι words d) (walkEquiv ι words d))
      ⟨r,(a,u),Fin.last _⟩ ⟨s,(c,z),y⟩ = 0
    rw [hb,blockDiagonal'_apply_ne _ _ _ rs]
  exact mul_eq_zero_of_left zero _

end Rigidity.E3.PC
