module

public import Rigidity.Euclidean3.Geometry.Motions

@[expose] public section

/-! Generic interpolation and skew forms for the spherical model of JT. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {p : Config n 4} {Y : Finset (Fin n)}

def pointRows (f : Fin 4 → Fin n) (p : Config n 4) : Mat4 := .of fun i j => p (f i) j

theorem pointRows_unit (hp : AlgebraicGeneric p) (f : Fin 4 → Fin n)
    (inj : Function.Injective f) : IsUnit (pointRows f p) := by
  let A : Matrix (Fin 4) (Fin 4) (Four.Poly n 4) := Matrix.of fun i k => MvPolynomial.X (f i,k)
  have eval (x : Config n 4) : Four.evaluate x A.det = (pointRows f x).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i k
    simp [A,Four.evaluate,flat,pointRows]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← eval,Four.eval_ne hp]
  let x : Config n 4 := fun u k => if u = f k then 1 else 0
  have h : pointRows f x = 1 := by
    ext i j
    simp [pointRows,x,inj.eq_iff,Matrix.one_apply]
  intro hz
  have z := eval x
  rw [hz,map_zero,h,Matrix.det_one] at z
  exact zero_ne_one z

theorem orthogonal_four (hp : AlgebraicGeneric p) (size : 4 ≤ Y.card) (v : Point 4)
    (h : ∀ i ∈ Y, p i ⬝ᵥ v = 0) : v = 0 := by
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq size
  let e := (equivFinOfCardEq card).symm
  let f : Fin 4 → Fin n := fun i => (e i).val
  apply mulVec_injective_of_isUnit (pointRows_unit hp f (fun _ _ h => e.injective (Subtype.ext h)))
  rw [mulVec_zero]
  exact funext fun i => h _ (sub (e i).property)

theorem interpolation (hp : AlgebraicGeneric p) (size : Y.card = 4) :
    ∃ A : Config n 4 →ₗ[ℝ] Mat4, ∀ q, Fits Y p q (A q) := by
  let e := (equivFinOfCardEq size).symm
  let f : Fin 4 → Fin n := fun i => (e i).val
  let P := pointRows f p
  have pu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (pointRows_unit hp f (fun _ _ h => e.injective (Subtype.ext h)))
  let A : Config n 4 →ₗ[ℝ] Mat4 :=
    { toFun := fun q => (P⁻¹ * pointRows f q)ᵀ
      map_add' := fun q r => by
        rw [show pointRows f (q+r) = pointRows f q + pointRows f r from rfl,
          Matrix.mul_add,transpose_add]
      map_smul' := fun t q => by
        rw [show pointRows f (t • q) = t • pointRows f q from rfl,
          Matrix.mul_smul,transpose_smul]
        rfl }
  refine ⟨A,?_⟩
  intro q i hi
  obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
  have eq : f k = i := congrArg Subtype.val hk
  rw [← eq]
  funext j
  change pointRows f q k j = ((P⁻¹ * pointRows f q)ᵀ *ᵥ p (f k)) j
  rw [mulVec_transpose]
  exact (congrArg (fun M : Mat4 => M k j) (P.mul_nonsing_inv_cancel_left (pointRows f q) pu)).symm

def quadratic (A : Mat4) (x : Point 4) : ℝ := x ⬝ᵥ A *ᵥ x

lemma skew_of_quadratic {A : Mat4} (h : ∀ y, quadratic A y = 0) : Aᵀ = -A := by
  have b (x y : Point 4) : x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ x = 0 := by
    have z := h (x+y)
    simp only [quadratic,mulVec_add,add_dotProduct,dotProduct_add] at z
    exact by linarith [show x ⬝ᵥ A *ᵥ x = 0 from h x,show y ⬝ᵥ A *ᵥ y = 0 from h y]
  ext i j
  have z := b (Pi.single i 1) (Pi.single j 1)
  simp only [mulVec_single_one,single_dotProduct,one_mul,transpose_apply] at z
  change A j i = -A i j
  change A i j + A j i = 0 at z
  linarith

lemma skew_pair {K : Mat4} (sk : Kᵀ = -K) (x y : Point 4) :
    x ⬝ᵥ K *ᵥ y + y ⬝ᵥ K *ᵥ x = 0 := by
  rw [dotProduct_mulVec,← mulVec_transpose,sk,neg_mulVec,neg_dotProduct,dotProduct_comm]
  ring

lemma skew_diag {K : Mat4} (sk : Kᵀ = -K) (x : Point 4) : x ⬝ᵥ K *ᵥ x = 0 := by
  linarith [skew_pair sk x x]

lemma skew_pinned {K : Mat4} (sk : Kᵀ = -K) (hp : AlgebraicGeneric p) (size : Y.card = 3)
    (pin : ∀ j ∈ Y, K *ᵥ p j = 0) (i : Fin n) : K *ᵥ p i = 0 := by
  by_cases hi : i ∈ Y
  · exact pin _ hi
  apply orthogonal_four hp (show 4 ≤ (insert i Y).card by rw [card_insert_of_notMem hi,size]) _
  intro j hj
  rcases mem_insert.mp hj with rfl | mem
  · exact skew_diag sk _
  have z := skew_pair sk (p j) (p i)
  rwa [pin j mem,dotProduct_zero,add_zero] at z

end Rigidity.E3
