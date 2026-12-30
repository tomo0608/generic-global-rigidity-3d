import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockRows
noncomputable section
open Finset Matrix Module Filter
open scoped Classical
namespace Rigidity.E3.Block
variable {n t : ℕ} {G : Graph n} {V W : Finset (Fin n)}
  {F D : Pairs n} {r : PairRank n}

def scalar (t : ℕ) (p : Config n 3) : Data n t :=
  fun i k => p i k • LinearMap.id

def slice (u : Vel n t) (a : Fin t) : Config n 3 := fun i k => u i k a

lemma scalar_rate (p : Config n 3) (u : Vel n t) (i j : Fin n) (a : Fin t) :
    rate (scalar t p) u i j a = vel p (slice u a) i j := by
  simp only [rate,scalar,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,vel,dotProduct,slice,sub_mul]

lemma scalar_null {u : Vel n t} {p : Config n 3} (fs : F ⊆ pairs V) :
    u ∈ null (scalar t p) F ↔ ∀ a, slice u a ∈ flex V p F := by
  simp_rw [mem_null,mem_flex fs]
  exact ⟨fun h a e he => (scalar_rate p u _ _ a).symm.trans (congrFun (h e he) a),
    fun h e he => funext fun a => (scalar_rate p u _ _ a).trans (h a e he)⟩

def scalar_equiv (t : ℕ) (p : Config n 3) (fs : F ⊆ pairs V) :
    null (scalar t p) F ≃ₗ[ℝ] (Fin t → flex V p F) where
  toFun u a := ⟨slice u.val a,(scalar_null fs).mp u.property a⟩
  invFun w := ⟨fun i k a => (w a).val i k,(scalar_null fs).mpr fun a => (w a).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalar_rank (t : ℕ) (p : Config n 3) (fs : F ⊆ pairs V) :
    dim (scalar t p) F = t * rowRank (restrict (graphOf F) V) 2 p := by
  have e := dim_null (scalar t p) F
  rw [(scalar_equiv t p fs).finrank_eq] at e
  have rn : rowRank (restrict (graphOf F) V) 2 p + finrank ℝ (flex V p F) =
      finrank ℝ (Config n 3) := (rowMap _ _ _).finrank_range_add_finrank_ker
  have g := congrArg (fun a => t*a) rn
  dsimp only at g
  rw [mul_add] at g
  have d : finrank ℝ (Vel n t) = t * finrank ℝ (Config n 3) := by
    simp [Vel,Vec,Config,Point,finrank_pi_fintype]
    ring
  rw [d,finrank_pi_fintype] at e
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  exact Nat.add_right_cancel (e.trans g.symm)

theorem scalar_dim (t : ℕ) {p : Config n 3} (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V) :
    dim (scalar t p) F = t * euclideanRank V F := by
  rw [scalar_rank t p fs,euclideanRank,rank_at_generic hp]

end Rigidity.E3.Block
