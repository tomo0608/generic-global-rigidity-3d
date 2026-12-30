import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorFrame

/-! Crossing of two lines through four generic points. Clearing the
intersection denominator gives a polynomial certificate that also tests
the cofactor row of the spoke to the fifth point. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cofactor
namespace Crossing
variable {n : ℕ} {p : Config n 2}
variable {R : Type} [CommRing R]

def area (u v : Fin 2 → R) := u 0 * v 1 - u 1 * v 0

def rows3 (u v w : Fin 2 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i => let x := ![u,v,w] i; ![x 0 ^ 2,x 0 * x 1,x 1 ^ 2]

def cert (a b c d e : Fin 2 → R) : R :=
  let u := a - b
  let v := c - d
  let h := area u v
  let t := area (c - a) v
  let s := area (c - a) u
  h * t * (t + h) * s * (s + h) * (rows3 u v (h • (a - e) + t • u)).det

lemma map_cert {K : Type} [CommRing K] (f : R →+* K) (a b c d e : Fin 2 → R) :
    f (cert a b c d e) = cert (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) (f ∘ e) := by
  simp only [cert,map_mul,RingHom.map_det,RingHom.mapMatrix_apply]
  have area_map (x y z w : Fin 2 → R) :
      f (area (x - y) (z - w)) = area (f ∘ x - f ∘ y) (f ∘ z - f ∘ w) := by
    simp [area]
  simp only [map_add,area_map]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rows3,area]

lemma distinct_config (i j k l m : Fin n) (distinct : ({i,j,k,l,m} : Finset _).card = 5) :
    ∃ x : Config n 2, x i = ![1,0] ∧ x j = ![-1,0] ∧ x k = ![0,1] ∧
      x l = ![0,-1] ∧ x m = ![1,1] := by
  let f : Fin 5 → Fin n := ![i,j,k,l,m]
  have e : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
  have c : (univ.image f).card = (univ : Finset (Fin 5)).card := by
    rw [card_univ,Fintype.card_fin,e]
    simpa [f] using distinct
  have inj : Function.Injective f := fun _ _ h =>
    (card_image_iff.mp c) (mem_univ _) (mem_univ _) h
  let z : Fin 5 → Point 2 := ![![1,0],![-1,0],![0,1],![0,-1],![1,1]]
  have eq (u) : Function.extend f z 0 (f u) = z u := inj.extend_apply _ _ _
  exact ⟨_,eq 0,eq 1,eq 2,eq 3,eq 4⟩

lemma good (hp : AlgebraicGeneric p) (i j k l m : Fin n)
    (distinct : ({i,j,k,l,m} : Finset _).card = 5) : cert (p i) (p j) (p k) (p l) (p m) ≠ 0 := by
  let y : Fin n → Fin 2 → Four.Poly n 2 := fun i j => MvPolynomial.X (i,j)
  let P := cert (y i) (y j) (y k) (y l) (y m)
  have ev (x : Config n 2) : Four.evaluate x P = cert (x i) (x j) (x k) (x l) (x m) := by
    have h (a) : Four.evaluate x ∘ y a = x a := by funext b; simp [y,Four.evaluate,flat]
    rw [show P = _ from rfl,map_cert,h,h,h,h,h]
  rw [← ev,Four.eval_ne hp]
  obtain ⟨x,xi,xj,xk,xl,xm⟩ := distinct_config i j k l m distinct
  intro bad
  have z := ev x
  rw [bad,map_zero,xi,xj,xk,xl,xm] at z
  norm_num [cert,Matrix.det_fin_three,area,rows3] at z
  change (4:ℝ) = 0 ∨ (-4:ℝ) = 0 ∨ (-4:ℝ) = 0 at z
  norm_num at z

lemma relation (u v r : Point 2) :
    area r v • u - area r u • v = area u v • r := by
  funext a
  fin_cases a <;> simp [area] <;> ring

lemma homogeneous (x : Point 2) (a : ℝ) :
    cofactorRow (a • x) = a ^ 2 • cofactorRow x := by
  funext i
  fin_cases i <;> simp [cofactorRow] <;> ring

lemma kernel (u v w : Point 2) (h : (rows3 u v w).det ≠ 0) (z : Point 3)
    (a : cofactorRow u ⬝ᵥ z = 0) (b : cofactorRow v ⬝ᵥ z = 0)
    (c : cofactorRow w ⬝ᵥ z = 0) : z = 0 := by
  have t : IsUnit (rows3 u v w) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  apply Matrix.mulVec_injective_of_isUnit t
  rw [mulVec_zero]
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

end Crossing

open Crossing in
lemma crossing {n} {p : Config n 2} (hp : AlgebraicGeneric p) (i j k l m : Fin n)
    (distinct : ({i,j,k,l,m} : Finset _).card = 5) :
    ∃ (y : Point 2) (a b c d : ℝ), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      y - p i = a • (p i - p j) ∧ y - p j = b • (p i - p j) ∧
      y - p k = c • (p k - p l) ∧ y - p l = d • (p k - p l) ∧
      ∀ z : Point 3, cofactorRow (y - p i) ⬝ᵥ z = 0 → cofactorRow (y - p k) ⬝ᵥ z = 0 →
        cofactorRow (y - p m) ⬝ᵥ z = 0 → z = 0 := by
  let u := p i - p j
  let v := p k - p l
  let h := area u v
  let t := area (p k - p i) v
  let s := area (p k - p i) u
  let w := h • (p i - p m) + t • u
  have n : h * t * (t + h) * s * (s + h) * (rows3 u v w).det ≠ 0 :=
    good hp i j k l m distinct
  simp only [mul_ne_zero_iff] at n
  obtain ⟨⟨⟨⟨⟨hh,ht⟩,ht'⟩,hs⟩,hs'⟩,det⟩ := n
  let y := p i + (t / h) • u
  have yi : y - p i = (t / h) • u := add_sub_cancel_left _ _
  have yk : y - p k = (s / h) • v := by
    have f : t • u - s • v = h • (p k - p i) := relation u v (p k - p i)
    apply (smul_right_injective (M := Point 2) hh)
    change h • (p i + (t / h) • u - p k) = h • ((s / h) • v)
    rw [smul_sub,smul_add,smul_smul,mul_div_cancel₀ _ hh,smul_smul,mul_div_cancel₀ _ hh]
    rw [smul_sub h (p k) (p i)] at f
    rw [sub_eq_iff_eq_add.mp f]
    abel
  have ym : h • (y - p m) = w := by
    change h • (p i + (t / h) • u - p m) = h • (p i - p m) + t • u
    rw [smul_sub,smul_add,smul_smul,mul_div_cancel₀ _ hh,smul_sub h (p i) (p m)]
    abel
  refine ⟨y,t / h,(t+h) / h,s / h,(s+h) / h,div_ne_zero ht hh,div_ne_zero ht' hh,
    div_ne_zero hs hh,div_ne_zero hs' hh,yi,?_,yk,?_,?_⟩
  · rw [add_div,div_self hh,add_smul,one_smul,← yi]
    abel
  · rw [add_div,div_self hh,add_smul,one_smul,← yk]
    abel
  intro z a b c
  rw [yi,homogeneous,smul_dotProduct,smul_eq_mul] at a
  rw [yk,homogeneous,smul_dotProduct,smul_eq_mul] at b
  apply kernel u v w det z
    ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ (div_ne_zero ht hh)))
    ((mul_eq_zero.mp b).resolve_left (pow_ne_zero _ (div_ne_zero hs hh)))
  rw [← ym,homogeneous,smul_dotProduct,c,smul_zero]

end Rigidity.E3.Cofactor
