import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlockScalar

/-! Each variable block acts on one tensor factor. Two different factors
commute, and scalar substitutions act on the entire tensor product. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Block

abbrev TensorIndex (d : Fin 3 → ℕ) := ∀ k : Fin 3, Fin (d k)

variable {d : Fin 3 → ℕ} {k l : Fin 3}

/-- Extend a matrix by the identity on the other two tensor factors. -/
def embed (k : Fin 3) (M : Matrix (Fin (d k)) (Fin (d k)) ℚ) :
    Matrix (TensorIndex d) (TensorIndex d) ℚ :=
  Matrix.of fun u v => if ∀ l, l ≠ k → u l = v l then M (u k) (v k) else 0

/-- The only possible intermediate index agrees with u off k and
has coordinate v k at k. -/
lemma embed_mul_apply (h : k ≠ l)
    (M : Matrix (Fin (d k)) (Fin (d k)) ℚ) (N : Matrix (Fin (d l)) (Fin (d l)) ℚ)
    (u v : TensorIndex d) :
    (embed (d := d) k M * embed (d := d) l N) u v =
      if ∀ j, j ≠ k → j ≠ l → u j = v j then M (u k) (v k) * N (u l) (v l) else 0 := by
  let w : TensorIndex d := Function.update u k (v k)
  have wk : w k = v k := Function.update_self _ _ _
  have off : ∀ j, j ≠ k → u j = w j := fun j ne => (Function.update_of_ne ne _ _).symm
  have same : (∀ j, j ≠ l → w j = v j) ↔ ∀ j, j ≠ k → j ≠ l → u j = v j := by
    constructor
    · exact fun a j jk jl => (off j jk).trans (a j jl)
    intro a j jl
    by_cases jk : j = k
    · subst j; exact wk
    exact (off j jk).symm.trans (a j jk jl)
  rw [Matrix.mul_apply,sum_eq_single_of_mem w (mem_univ w)]
  · simp only [embed,Matrix.of_apply,if_pos off,wk,← off l h.symm,same,mul_ite,mul_zero]
  intro z _ ne
  simp only [embed,Matrix.of_apply]
  split_ifs with a b
  · apply (ne ?_).elim
    funext j
    by_cases jk : j = k
    · subst j; exact (b k h).trans wk.symm
    exact (a j jk).symm.trans (off j jk)
  all_goals simp

theorem embed_commute (h : k ≠ l) (M : Matrix (Fin (d k)) (Fin (d k)) ℚ)
    (N : Matrix (Fin (d l)) (Fin (d l)) ℚ) :
    Commute (embed (d := d) k M) (embed (d := d) l N) := by
  change embed (d := d) k M * embed (d := d) l N =
    embed (d := d) l N * embed (d := d) k M
  ext u v
  rw [embed_mul_apply h,embed_mul_apply h.symm,mul_comm]
  have e : (∀ j, j ≠ k → j ≠ l → u j = v j) ↔ ∀ j, j ≠ l → j ≠ k → u j = v j :=
    ⟨fun a j jl jk => a j jk jl,fun a j jk jl => a j jl jk⟩
  exact if_congr e rfl rfl

@[simp] theorem embed_scalar (k : Fin 3) (c : ℚ) :
    embed (d := d) k (c • 1) = c • 1 := by
  ext u v
  by_cases eq : u = v
  · subst v; simp [embed]
  simp only [embed,Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply,if_neg eq,smul_zero]
  split
  · next off =>
      have ne : u k ≠ v k := fun e => eq (funext fun j => by
        by_cases jk : j = k
        · subst j; exact e
        exact off j jk)
      rw [if_neg ne,smul_zero]
  rfl

end Rigidity.E3.Block
