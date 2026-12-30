import Rigidity.Euclidean3.Cancellation.SignedSpanning
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Signed
variable {n : ℕ} {G : Graph n} {V W U : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n} {ι : Type} [Fintype ι]


open GHT
variable {B : Pairs n} {D : Extra G V B → StressMatrix n}

abbrev Constraints (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) :=
  StressSlots n ⊕ Extra G V B

def system (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) :
    Matrix (Constraints G V B) (Entries n) (Four.Poly n 3) :=
  .of (Sum.elim (stressSystem G V) (fun e : Extra G V B => -Pi.single e.val 1))

lemma system_eval (x : Entries n → ℝ) (e : Extra G V B) :
    ((system G V B).map (Four.evaluate p) *ᵥ x) (.inr e) = -x e.val := by
  simp [system,mulVec,dotProduct,Pi.single_apply,ite_mul]

lemma system_inj (hp : AlgebraicGeneric p) (b : Basis G V B) :
    Function.Injective ((system G V B).map (Four.evaluate p)).mulVec := by
  apply (Four.injective_ker _).mpr
  intro x k
  have m : Stress G V p (asMatrix x) :=
    (stress_system_iff x).mp (funext fun i => congrFun k (.inl i))
  have z (e : Extra G V B) : (asMatrix x) e.val.1 e.val.2 = 0 :=
    neg_eq_zero.mp ((system_eval (p := p) x e).symm.trans (congrFun k (.inr e)))
  have zero := supported_zero hp b m z
  exact funext fun i => congrArg (fun N : StressMatrix n => N i.1 i.2) zero

def gram (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) :=
  (system G V B)ᵀ * system G V B

def numerator (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) :=
  (gram G V B).adjugate * (system G V B)ᵀ

lemma denominator_ne (hp : AlgebraicGeneric p) (b : Basis G V B) :
    Four.evaluate p (gram G V B).det ≠ 0 := by
  rw [gram,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,transpose_map]
  exact (Four.gram_inj _).mpr (system_inj hp b)

lemma cleared (h : Normal G V B p D) (e : Extra G V B) (i : Entries n) :
    Four.evaluate p (numerator G V B i (.inr e)) =
      Four.evaluate p (gram G V B).det * entries (D e) i := by
  let E := Four.evaluate p
  let A := (system G V B).map E
  have rhs : A *ᵥ entries (D e) = Pi.single (.inr e) 1 := by
    funext j
    cases j with
    | inl k =>
      rw [Pi.single_eq_of_ne (by simp)]
      exact congrFun ((stress_system_iff (entries (D e))).mpr (h e).1) k
    | inr k =>
      rw [show A = _ from rfl,system_eval,Pi.single_apply]
      simpa [entries] using (h e).2 k
  have eq : numerator G V B * system G V B =
      (gram G V B).det • (1 : Matrix (Entries n) (Entries n) (Four.Poly n 3)) := by
    rw [numerator,Matrix.mul_assoc]
    exact adjugate_mul (gram G V B)
  have val : (numerator G V B).map E * A =
      E (gram G V B).det • (1 : Matrix (Entries n) (Entries n) ℝ) := by
    unfold A
    rw [← Matrix.map_mul,eq]
    ext a b
    by_cases k : a = b <;> simp [Matrix.one_apply,k]
  have q := congrArg (fun T : Matrix (Entries n) (Entries n) ℝ => T *ᵥ entries (D e)) val
  dsimp only at q
  rw [← mulVec_mulVec,rhs,mulVec_single_one] at q
  simpa [mulVec,dotProduct,Matrix.one_apply,ite_mul,E] using congrFun q i


/-- Polynomial after clearing a common denominator in every row.
Its coefficients include the signs of all permutations in the determinant. -/
def polynomial (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) (U : Finset (Fin n))
    (f : U → Extra G V B) : Four.Poly n 3 :=
  Matrix.det (.of fun i j : U => numerator G V B (i.val,j.val) (.inr (f i)))

lemma polynomial_eval (h : Normal G V B p D) (f : U → Extra G V B) :
    Four.evaluate p (polynomial G V B U f) =
      Four.evaluate p (gram G V B).det ^ U.card * (mixed U D f).det := by
  rw [polynomial,RingHom.map_det,RingHom.mapMatrix_apply,← Fintype.card_coe U,← det_smul]
  congr 1
  ext i j
  exact cleared h (f i) (i.val,j.val)

def Cancel (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) (U : Finset (Fin n)) :=
  ∀ f : U → Extra G V B, ∀ m, MvPolynomial.coeff m (polynomial G V B U f) = 0

lemma cancel_iff (hp : AlgebraicGeneric p) (b : Basis G V B) (h : Normal G V B p D) :
    Cancel G V B U ↔ ∀ f, (mixed U D f).det = 0 := by
  have nz := pow_ne_zero U.card (denominator_ne hp b)
  unfold Cancel
  apply forall_congr'
  intro f
  have eq : (∀ m, MvPolynomial.coeff m (polynomial G V B U f) = 0) ↔
      polynomial G V B U f = 0 := by
    exact ⟨fun z => MvPolynomial.ext _ _ fun m => by rw [z,MvPolynomial.coeff_zero],
      fun z m => by rw [z,MvPolynomial.coeff_zero]⟩
  rw [eq,← (show Function.Injective (Four.evaluate p) from hp).eq_iff,
    map_zero,polynomial_eval h,mul_eq_zero,or_iff_right nz]

theorem cancellation (big : 5 ≤ V.card) (sub : W ⊆ V) (size : W.card = 4)
    (b : Basis G V B) : Cancel G V B (V \ W) ↔ ¬ GGR G V := by
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨D,h⟩ := normal_exists hp b
  exact (cancel_iff hp b h).trans (cancellation_iff hp big sub size (Normal.spans hp b h))

theorem signed_obstruction (criterion : Statement.coverCriterion)
    (big : 5 ≤ V.card) (rr : RR G V) (sub : W ⊆ V) (size : W.card = 4)
    (b : Basis G V B) :
    Cancel G V B (V \ W) ↔ K55 G V ∨ TightObstruction G V := by
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨D,h⟩ := normal_exists hp b
  exact (cancel_iff hp b h).trans
    (obstruction_iff criterion hp big rr sub size (Normal.spans hp b h))

end Rigidity.E3.Signed
