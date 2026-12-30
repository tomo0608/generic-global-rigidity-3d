import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockPencil
import Rigidity.Euclidean3.Complexity.LinearAlgebra.IntegerGrid
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

abbrev Assignment (n t : ℕ) := Fin n → Fin 3 → Matrix (Fin t) (Fin t) ℚ

def expand (B : Pencil n) (M : Assignment n t) :
    Matrix (Ix n × Fin t) (Ix n × Fin t) ℚ :=
  Matrix.of fun a b => ∑ k, ∑ i, (B a.1 b.1 k i : ℚ) * M i k a.2 b.2

def castMat (M : Matrix (Fin t) (Fin t) ℚ) := M.map (algebraMap ℚ ℝ)
def asData (M : Assignment n t) : Data n t := fun i k => (castMat (M i k)).mulVecLin

lemma compatible_cast (M : Assignment n t)
    (h : ∀ i j k l, k ≠ l → Commute (M i k) (M j l)) : Compatible (asData M) := by
  intro i j k l ne
  have e : castMat (M i k) * castMat (M j l) = castMat (M j l) * castMat (M i k) := by
    rw [castMat,castMat,← Matrix.map_mul,← Matrix.map_mul,(h i j k l ne).eq]
  apply LinearMap.ext
  intro u
  change castMat (M i k) *ᵥ (castMat (M j l) *ᵥ u) =
    castMat (M j l) *ᵥ (castMat (M i k) *ᵥ u)
  rw [mulVec_mulVec,mulVec_mulVec,e]

def pack (n t : ℕ) : Space n t ≃ₗ[ℝ] (Ix n × Fin t → ℝ) where
  toFun u a := u a.1 a.2
  invFun z a b := z (a,b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma expand_apply (B : Pencil n) (M : Assignment n t) (u : Space n t) :
    (expand B M).map (algebraMap ℚ ℝ) *ᵥ pack n t u =
      pack n t (evaluate B (asData M) u) := by
  funext ⟨a,x⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.map_apply,expand,Matrix.of_apply,
    map_sum,map_mul,map_intCast,pack,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    evaluate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,asData,Matrix.mulVecLin_apply,
    castMat,sum_mul,mul_sum,mul_assoc]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

lemma expand_real_rank (B : Pencil n) (M : Assignment n t) :
    ((expand B M).map (algebraMap ℚ ℝ)).rank =
      finrank ℝ (LinearMap.range (evaluate B (asData M))) := by
  have e : ((expand B M).map (algebraMap ℚ ℝ)).mulVecLin =
      (pack n t).toLinearMap.comp ((evaluate B (asData M)).comp (pack n t).symm.toLinearMap) := by
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := (pack n t).surjective u
    simp only [Matrix.mulVecLin_apply,expand_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [Matrix.rank,e,LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (pack n t).symm.surjective),LinearEquiv.finrank_map_eq]

end Rigidity.E3.Block
