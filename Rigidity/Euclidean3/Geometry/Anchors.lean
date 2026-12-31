module

public import Rigidity.Euclidean3.Elimination.Criteria
public import Rigidity.FourGeneric

@[expose] public section

/-! A common generic placement attains the maximum for every active graph.
Four generic anchors determine a point, including for nongeneric competitors. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3}

lemma at_generic (hp : AlgebraicGeneric p) (q : Config n 3) (G : Graph n) :
    rowRank G 2 q ≤ rowRank G 2 p := by
  obtain ⟨H,sub,sp,ind⟩ := basis_rows G 2 q
  have ip : IndependentAt H 2 p := by
    have two : (2 : ℝ) = (↑(1 : ℕ) : ℝ) + 1 := by norm_num
    rw [two] at ind ⊢
    apply Four.generic_independent_of_witness 1 hp q
    unfold IndependentAt at ind
    rw [Four.weights_integer] at ind
    have eq : Four.signs H 1 q = Four.signs H 1 p := by funext i; simp [Four.signs]
    rwa [eq] at ind
  calc
    _ ≤ rowRank H 2 q := rank_mono_spans sp
    _ = rowRank H 2 p := (rank_independent ind).trans (rank_independent ip).symm
    _ ≤ _ := rank_mono sub

theorem rank_at_generic (hp : AlgebraicGeneric p) (G : Graph n) (V : Finset (Fin n)) :
    rank G V = rowRank (restrict G V) 2 p := by
  have h : IsGreatest (Set.range fun q : Config n 3 => rowRank (restrict G V) 2 q)
      (rowRank (restrict G V) 2 p) := by
    refine ⟨⟨p,rfl⟩,?_⟩
    rintro _ ⟨q,rfl⟩
    exact at_generic hp q _
  exact h.csSup_eq

theorem generic_exists (n : ℕ) : ∃ p : Config n 3, AlgebraicGeneric p :=
  (Four.dense_algebraic n 3).nonempty

def frame (o : Fin n) (f : Fin 3 → Fin n) (p : Config n 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => p (f i) k - p o k

lemma frame_unit (hp : AlgebraicGeneric p) (o : Fin n) (f : Fin 3 → Fin n)
    (inj : Function.Injective f) (away : ∀ k, f k ≠ o) : IsUnit (frame o f p) := by
  let A : Matrix (Fin 3) (Fin 3) (Four.Poly n 3) :=
    Matrix.of fun i k => MvPolynomial.X (f i,k) - MvPolynomial.X (o,k)
  have eval (x : Config n 3) : Four.evaluate x A.det = (frame o f x).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i k
    simp [A, Four.evaluate, flat,frame]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← eval, Four.eval_ne hp]
  let x : Config n 3 := fun u k => if u = f k then 1 else 0
  have h : frame o f x = 1 := by
    ext i j
    simp [frame,x,inj.eq_iff,(away j).symm,Matrix.one_apply]
  intro hz
  have z := eval x
  rw [hz,map_zero,h,Matrix.det_one] at z
  exact zero_ne_one z

theorem anchors (hp : AlgebraicGeneric p) (size : 4 ≤ W.card) (x y : Point 3)
    (eq : ∀ i ∈ W, sq x (p i) = sq y (p i)) : x = y := by
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq
    (show 3 ≤ (W.erase o).card by rw [card_erase_of_mem ho]; omega)
  let e := (equivFinOfCardEq card).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have hm (k) : f k ≠ o ∧ f k ∈ W := mem_erase.mp (sub (e k).property)
  apply Matrix.mulVec_injective_of_isUnit
    (frame_unit hp o f (fun _ _ h => e.injective (Subtype.ext h)) (fun i => (hm i).1))
  funext i
  have h : sq x (p (f i)) - sq x (p o) - (sq y (p (f i)) - sq y (p o)) =
      -2 * ((frame o f p *ᵥ x) i - (frame o f p *ᵥ y) i) := by
    simp only [sq,measure_sq,mulVec,dotProduct,frame,Matrix.of_apply,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [eq _ (hm i).2,eq _ ho] at h
  linarith

end Rigidity.E3
