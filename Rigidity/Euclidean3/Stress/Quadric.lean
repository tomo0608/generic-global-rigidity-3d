module

public import Rigidity.Euclidean3.Geometry.AffineStar

@[expose] public section

/-! Orthogonality at ten generic homogeneous points forces skewness. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {W : Finset (Fin n)} {p : Config n 3} {a : Fin n → ℝ}

def symTerms (M : Mat4) : Point 10 :=
  ![M 0 0,M 0 1 + M 1 0,M 0 2 + M 2 0,M 0 3 + M 3 0,M 1 1,
    M 1 2 + M 2 1,M 1 3 + M 3 1,M 2 2,M 2 3 + M 3 2,M 3 3]

lemma symTerms_zero {M : Mat4} (h : symTerms M = 0) : Mᵀ = -M := by
  have e : ∀ i, symTerms M i = 0 := fun i => congrFun h i
  simp [symTerms,Fin.forall_fin_succ] at e
  ext i j
  change M j i = -M i j
  fin_cases i <;> fin_cases j <;> linarith! only [e]

lemma paired_terms (M : Mat4) (p : Config n 3) (f : Fin 10 → Fin n) (i : Fin 10) :
    (symTerms M ᵥ* quadEval p f) i = quadratic M (Fin.cons 1 (p (f i))) := by
  let x := p (f i)
  have col : (fun j => quadEval p f j i) =
      ![1*1,1*x 0,1*x 1,1*x 2,x 0*x 0,x 0*x 1,x 0*x 2,x 1*x 1,x 1*x 2,x 2*x 2] := by
    funext j
    fin_cases j <;> rfl
  change symTerms M ⬝ᵥ (fun j => quadEval p f j i) = _
  rw [col]
  simp [quadratic,Matrix.mulVec,dotProduct,symTerms,x,Fin.sum_univ_succ]
  ring

theorem ten_skew (hp : AlgebraicGeneric p) (nz : ∀ i, a i ≠ 0) (sz : 10 ≤ W.card)
    {M : Mat4} (zero : ∀ i ∈ W, quadratic M (homogenize p a i) = 0) : Mᵀ = -M := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq sz
  let e := (equivFinOfCardEq card).symm
  let f := fun i => (e i).val
  apply symTerms_zero
  apply vecMul_injective_of_isUnit (quad_unit hp f (fun _ _ h => e.injective (Subtype.ext h)))
  dsimp only
  rw [zero_vecMul]
  funext i
  rw [paired_terms]
  have q := zero (f i) (sub (e i).property)
  change (a (f i) • (Fin.cons 1 (p (f i)) : Point 4)) ⬝ᵥ
    M *ᵥ (a (f i) • (Fin.cons 1 (p (f i)) : Point 4)) = 0 at q
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at q
  exact (mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (nz _))).resolve_left (nz _)

end Rigidity.E3
