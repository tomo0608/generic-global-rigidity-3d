module

public import Rigidity.Euclidean3.LocalRigidity.Circuit

@[expose] public section

/-! The planar cofactor matrix is polynomial in the point coordinates.
One algebraically generic placement realizes every row rank. -/
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V X : Finset (Fin n)} {p q : Config n 2} {u : Config n 3} {F D : Pairs n}

def symbol (i j : Fin n) : Fin 3 → Four.Poly n 2 :=
  let x : Four.Poly n 2 := MvPolynomial.X (i,0) - MvPolynomial.X (j,0)
  let y : Four.Poly n 2 := MvPolynomial.X (i,1) - MvPolynomial.X (j,1)
  ![x^2,x*y,y^2]

lemma symbol_eval (p : Config n 2) (i j : Fin n) (k : Fin 3) :
    Four.evaluate p (symbol i j k) = cofactorRow (p i - p j) k := by
  fin_cases k <;> simp [symbol,cofactorRow,Four.evaluate,flat]

def formalMatrix (F : Pairs n) : Matrix F (Fin n × Fin 3) (Four.Poly n 2) :=
  Matrix.of fun e t =>
    let w := symbol e.val.1 e.val.2 t.2
    if t.1 = e.val.1 then w else if t.1 = e.val.2 then -w else 0

lemma formal_eval (F : Pairs n) (p : Config n 2) :
    (formalMatrix F).map (Four.evaluate p) = cofactorMatrix F p := by
  ext e t
  simp only [formalMatrix,cofactorMatrix,of_apply,Matrix.map_apply]
  split_ifs <;> simp [symbol_eval]

lemma maximal (hp : AlgebraicGeneric p) (q : Config n 2) (F : Pairs n) :
    (cofactorMatrix F q).rank ≤ (cofactorMatrix F p).rank := by
  obtain ⟨κ,a,inj,sp,ind⟩ := exists_linearIndependent' ℝ (cofactorMatrix F q).col
  letI : Fintype κ := Fintype.ofInjective a inj
  let B := (formalMatrix F).submatrix id a
  have eval (x : Config n 2) : Four.evaluate x (Bᵀ * B).det =
      (((cofactorMatrix F x).submatrix id a)ᵀ * (cofactorMatrix F x).submatrix id a).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map,← formal_eval]
    rfl
  have nz : Four.evaluate q (Bᵀ * B).det ≠ 0 := by
    rw [eval]
    exact (Four.gram_inj _).mpr (Matrix.mulVec_injective_iff.mpr ind)
  have h : Four.evaluate p (Bᵀ * B).det ≠ 0 :=
    (Four.eval_ne hp _).mpr (fun eq => nz (by rw [eq,map_zero]))
  rw [eval] at h
  have li : LinearIndependent ℝ ((cofactorMatrix F p).col ∘ a) :=
    Matrix.mulVec_injective_iff.mp ((Four.gram_inj _).mp h)
  rw [← Matrix.finrank_span_range_col,← sp,finrank_span_eq_card ind,← finrank_span_eq_card li,
    ← Matrix.finrank_span_range_col]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

theorem rank_at (hp : AlgebraicGeneric p) (F : Pairs n) :
    cofactorRank F = (cofactorMatrix F p).rank := by
  have h : IsGreatest (Set.range fun q : Config n 2 => (cofactorMatrix F q).rank)
      (cofactorMatrix F p).rank := by
    refine ⟨⟨p,rfl⟩,?_⟩
    rintro _ ⟨q,rfl⟩
    exact maximal hp q _
  exact h.csSup_eq

lemma generic (n : ℕ) : ∃ p : Config n 2, AlgebraicGeneric p :=
  (Four.dense_algebraic n 2).nonempty

def rate (p : Config n 2) (u : Config n 3) (i j : Fin n) :=
  cofactorRow (p i - p j) ⬝ᵥ (u i - u j)

lemma row_symm (a b : Point 2) : cofactorRow (a - b) = cofactorRow (b - a) := by
  funext k
  fin_cases k <;> simp [cofactorRow] <;> ring

lemma rate_flip (p : Config n 2) (u : Config n 3) (i j : Fin n) : rate p u i j = -rate p u j i := by
  rw [rate,rate,row_symm,← dotProduct_neg,neg_sub]

def rows (F : Pairs n) (p : Config n 2) : Config n 3 →ₗ[ℝ] (F → ℝ) :=
  (cofactorMatrix F p).mulVecLin.comp (LinearEquiv.curry ℝ ℝ (Fin n) (Fin 3)).symm.toLinearMap

lemma rank_eq (hp : AlgebraicGeneric p) (F : Pairs n) :
    cofactorRank F = Module.finrank ℝ (LinearMap.range (rows F p)) := by
  rw [rank_at hp,rows,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (LinearEquiv.curry ℝ ℝ (Fin n) (Fin 3)).symm.surjective)]
  exact (Matrix.finrank_range_mulVecLin _).symm

lemma rows_apply (fs : F ⊆ pairs V) (p : Config n 2) (u : Config n 3) (e : F) :
    rows F p u e = rate p u e.val.1 e.val.2 := by
  have ne : e.val.1 ≠ e.val.2 := (mem_filter.mp (fs e.property)).2.ne
  change (cofactorMatrix F p *ᵥ flat u) e = _
  rw [mulVec,dotProduct,Fintype.sum_prod_type,sum_comm]
  unfold rate dotProduct
  refine sum_congr rfl ?_
  intro k _
  let d := cofactorRow (p e.val.1 - p e.val.2) k
  have a (i) : cofactorMatrix F p e (i,k) * flat u (i,k) =
      (if i = e.val.1 then d * u i k else 0) - (if i = e.val.2 then d * u i k else 0) := by
    by_cases h : i = e.val.1
    · subst i; simp [cofactorMatrix,d,ne,flat]
    by_cases b : i = e.val.2 <;> simp [cofactorMatrix,d,h,b,flat,ne.symm]
  simp_rw [a]
  rw [sum_sub_distrib]
  simp [d,mul_sub]

end Rigidity.E3.Cofactor
