module

public import Rigidity.Euclidean3.Geometry.Homogeneous
public import Rigidity.Euclidean3.Geometry.Equality

@[expose] public section

/-! Linear algebra for JT Lemma 4.2. We use polarization over the reals in
place of polynomial factorization. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
namespace Five
abbrev Tuple := Config 5 4
abbrev Space := Submodule ℝ Tuple
variable {p : Tuple} {U : Space} {o : Fin 5} {A : Tuple →ₗ[ℝ] Mat4}

def residual (p : Tuple) (o : Fin 5) (A : Tuple →ₗ[ℝ] Mat4) : Tuple →ₗ[ℝ] Point 4 where
  toFun q := q o - A q *ᵥ p o
  map_add' q r := by
    simp only [Pi.add_apply,map_add,add_mulVec]
    abel
  map_smul' t q := by
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sub]
    congr 1
    ext i
    simp only [mulVec,dotProduct,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

variable {C : Tuple →ₗ[ℝ] Point 4}
def Proportional (U : Space) (A : Tuple →ₗ[ℝ] Mat4) (C : Tuple →ₗ[ℝ] Point 4) : Prop :=
  ∀ y, ∀ q ∈ U, ∀ r ∈ U, quadratic (A q) y * (y ⬝ᵥ C r) = quadratic (A r) y * (y ⬝ᵥ C q)

lemma vanish_on_dense (v : Point 4) (nz : v ≠ 0) (B : Mat4)
    (h : ∀ y, y ⬝ᵥ v ≠ 0 → quadratic B y = 0) : ∀ y, quadratic B y = 0 := by
  have vv : v ⬝ᵥ v ≠ 0 := fun z => nz (Four.dot_self_zero z)
  intro y
  by_cases eq : y ⬝ᵥ v = 0
  · have a := h (y+v) (by rw [add_dotProduct,eq,zero_add]; exact vv)
    have b := h (y-v) (by rw [sub_dotProduct,eq,zero_sub]; exact neg_ne_zero.mpr vv)
    have c := h v vv
    simp only [quadratic,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
      dotProduct_sub] at a b c ⊢
    linarith
  exact h y eq

lemma Proportional.kernel (prop : Proportional U A C) {r : Tuple} (hr : r ∈ U)
    (nz : C r ≠ 0) {q : Tuple} (hq : q ∈ U) (zero : C q = 0) : (A q)ᵀ = -A q := by
  apply skew_of_quadratic
  apply vanish_on_dense _ nz
  intro y ne
  have z := prop y q hq r hr
  rw [zero,dotProduct_zero,mul_zero] at z
  exact (mul_eq_zero.mp z).resolve_right ne

abbrev Upper := ↥(pairs (univ : Finset (Fin 4)))

def record (U : Space) (A : Tuple →ₗ[ℝ] Mat4) (C : Tuple →ₗ[ℝ] Point 4)
    (y : Point 4) : U →ₗ[ℝ] (Upper → ℝ) × ℝ where
  toFun q := (fun e => A q.val e.val.1 e.val.2, y ⬝ᵥ C q.val)
  map_add' q r := by
    simp only [Submodule.coe_add,map_add,Matrix.add_apply,dotProduct_add]
    rfl
  map_smul' t q := by
    simp only [Submodule.coe_smul_of_tower,map_smul,Matrix.smul_apply,dotProduct_smul,
      RingHom.id_apply]
    rfl

lemma skew_upper_zero {B : Mat4} (sk : Bᵀ = -B)
    (zero : ∀ e : Upper, B e.val.1 e.val.2 = 0) : B = 0 := by
  have upper (i j : Fin 4) (lt : i < j) : B i j = 0 :=
    zero ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,lt⟩⟩
  ext i j
  have s : B i j = -B j i := congrArg (fun M : Mat4 => M j i) sk
  change B i j = 0
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact upper _ _ lt
  · linarith
  rw [s,upper _ _ gt,neg_zero]

lemma residual_direction (fit : ∀ q, Fits (univ.erase o) p q (A q))
    (prop : Proportional U A (residual p o A)) (dim : 8 ≤ Module.finrank ℝ U)
    {r} (hr : r ∈ U) (nz : residual p o A r ≠ 0) (y : Point 4) :
    ∃ q ∈ U, residual p o A q ≠ 0 ∧ y ⬝ᵥ residual p o A q = 0 := by
  by_contra! bad
  let f := record U A (residual p o A) y
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro q h
    have second : y ⬝ᵥ residual p o A q.val = 0 := congrArg Prod.snd h
    have zero : residual p o A q.val = 0 := by_contra fun ne => bad _ q.property ne second
    have sk := prop.kernel hr nz q.property zero
    have z := skew_upper_zero sk (fun e => congrFun (congrArg Prod.fst h) e)
    apply Subtype.ext
    funext i
    change q.val i = 0
    by_cases he : i = o
    · change q.val o - A q.val *ᵥ p o = 0 at zero
      rw [he,sub_eq_zero.mp zero,z,zero_mulVec]
    rw [fit q.val i (mem_erase.mpr ⟨he,mem_univ _⟩),z,zero_mulVec]
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have ct := pairs_twice (univ : Finset (Fin 4))
  simp only [card_univ,Fintype.card_fin] at ct
  simp only [Upper,Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,Module.finrank_self] at le
  omega

end Five
end Rigidity.E3
