import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockExpand
import Rigidity.Euclidean3.Geometry.RationalRank
import Rigidity.Euclidean3.Complexity.LinearAlgebra.TensorSlots
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

abbrev TensorData (n : ℕ) (d : Fin 3 → ℕ) :=
  Fin n → (k : Fin 3) → Matrix (Fin (d k)) (Fin (d k)) ℚ

abbrev volume (d : Fin 3 → ℕ) := Fintype.card (TensorIndex d)

lemma volume_eq (d : Fin 3 → ℕ) : volume d = ∏ k, d k := by
  simp [volume,TensorIndex,Fintype.card_pi]

variable {d : Fin 3 → ℕ}

def liftTensor (M : TensorData n d) : Assignment n (volume d) :=
  fun i k => Matrix.reindexAlgEquiv ℚ ℚ (Fintype.equivFin (TensorIndex d)) (embed k (M i k))

lemma lift_compatible (M : TensorData n d) : Compatible (asData (liftTensor M)) := by
  apply compatible_cast
  intro i j k l h
  exact (embed_commute (d := d) h (M i k) (M j l)).map
    (Matrix.reindexAlgEquiv ℚ ℚ (Fintype.equivFin (TensorIndex d)))

def pointTensor (d : Fin 3 → ℕ) (p : Fin n → Fin 3 → ℕ) : TensorData n d :=
  fun i k => (p i k : ℚ) • 1

lemma lift_point (d : Fin 3 → ℕ) (p : Fin n → Fin 3 → ℕ) :
    asData (liftTensor (pointTensor d p)) =
      scalar (volume d) (fun i k => (p i k : ℝ)) := by
  funext i k
  have e : liftTensor (pointTensor d p) i k =
      (p i k : ℚ) • (1 : Matrix (Fin (volume d)) (Fin (volume d)) ℚ) := by
    unfold liftTensor pointTensor
    rw [embed_scalar,map_smul,map_one]
  unfold asData
  rw [e]
  have g : castMat ((p i k : ℚ) • (1 : Matrix (Fin (volume d)) (Fin (volume d)) ℚ)) =
      (p i k : ℝ) • 1 := by
    ext a b
    by_cases h : a = b <;> simp [castMat,Matrix.one_apply,h]
  rw [g]
  apply LinearMap.ext
  intro u
  funext a
  simp [scalar,mulVec,dotProduct,Matrix.one_apply,ite_mul]

def tensorRank (B : Pencil n) (M : TensorData n d) :=
  (expand B (liftTensor M)).rank

lemma tensor_eq (M : TensorData n d) (F : Pairs n) :
    tensorRank (pencil F) M = dim (asData (liftTensor M)) F := by
  rw [tensorRank,← rational_rank,expand_real_rank,eval_dim]

theorem tensor_upper (G : Graph n) (M : TensorData n d) :
    tensorRank (pencil (edges G univ)) M ≤ volume d * rank G univ := by
  rw [tensor_eq,← euclideanRank_edges]
  exact upper (lift_compatible M) (filter_subset _ _)

theorem tensor_witness (G : Graph n) :
    ∃ p : Fin n → Fin 3 → ℕ, (∀ i k, p i k ≤ 6*n) ∧
      ∀ d, tensorRank (pencil (edges G univ)) (pointTensor d p) = volume d * rank G univ := by
  obtain ⟨p,b,hp⟩ := rank_grid G
  refine ⟨p,b,fun d => ?_⟩
  have ge : restrict G univ = G := by ext; simp [restrict]
  rw [tensor_eq,lift_point,scalar_rank _ _ (show edges G univ ⊆ pairs univ from filter_subset _ _),
    graphOf_edges,ge,ge,hp]

theorem tensor_maximum (G : Graph n) (d : Fin 3 → ℕ) :
    IsGreatest (Set.range fun M : TensorData n d => tensorRank (pencil (edges G univ)) M)
      (volume d * rank G univ) := by
  obtain ⟨p,_,h⟩ := tensor_witness G
  refine ⟨⟨pointTensor d p,h d⟩,?_⟩
  rintro _ ⟨M,rfl⟩
  exact tensor_upper G M

end Rigidity.E3.Block
