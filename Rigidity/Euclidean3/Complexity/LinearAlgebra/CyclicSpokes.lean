module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicBasic

@[expose] public section

/-! Interpolation on a four-set of neighbours. Redundancy of one more
spoke gives the two dependent extension forms of Jackson–Tanigawa. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cyclic
open FiveProof FiveProof.Star
variable {n : ℕ} {G : Graph n} {V S : Finset (Fin n)} {p q r : Config n 4}
  {v w : Fin n} {A B : Mat4} {x y : Point 4} {L : Config n 4 →ₗ[ℝ] Mat4}

lemma quad_cont (B : Mat4) : Continuous (quadratic B) := by
  unfold quadratic mulVec dotProduct
  fun_prop

lemma dot_cont (x : Point 4) : Continuous (fun y => y ⬝ᵥ x) := by
  unfold dotProduct
  fun_prop

lemma centre (hp : AlgebraicGeneric p) (sz : 4 ≤ S.card) (f : Fits S p q A)
    (eq : ∀ i ∈ S, p i ⬝ᵥ x + y ⬝ᵥ q i = 0) :
    x = -(Aᵀ *ᵥ y) := by
  apply eq_neg_of_add_eq_zero_left
  apply orthogonal_four hp sz
  intro i hi
  rw [dotProduct_add,dotProduct_comm (p i) (Aᵀ *ᵥ y),mulVec_transpose,← dotProduct_mulVec,← f i hi]
  exact eq _ hi

lemma degree_four (red : Redundant G V) (hv : v ∈ V) (hp : AlgebraicGeneric p)
    (four : (nbr G V v).card = 4)
    (m : Motion (restrict G (V.erase v)) p q) : TrivialOn (nbr G V v) p q := by
  obtain ⟨L,fit⟩ := interpolation hp four
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nbr G V v).card by omega)
  let T := (nbr G V v).erase w
  have no : v ∉ T := fun h => notMem_erase _ _ (nbr_subset (mem_erase.mp h).2)
  have sz : (insert v T).card = 4 := by
    rw [card_insert_of_notMem no,show T = _ from rfl,card_erase_of_mem hw,four]
  refine ⟨L q,skew_of_quadratic ?_,fit q⟩
  apply vary_eq hp v (quad_cont _) continuous_const
  intro y hy
  obtain ⟨M,k⟩ := interpolation hy sz
  let Q := Function.update q v 0
  let x := -((M Q)ᵀ *ᵥ y)
  have yz : M Q *ᵥ y = 0 := by simpa [Q] using (k Q v (mem_insert_self _ _)).symm
  have z : y ⬝ᵥ x = 0 := by rw [show x = _ from rfl,polar_flip,yz,dotProduct_zero,neg_zero]
  have all := spoke red hv hw hy m z (by
    intro i hi
    have ne := (mem_erase.mp (nbr_subset (mem_erase.mp hi).2)).1
    have e : q i = M Q *ᵥ p i := by
      simpa [Q,ne] using k Q i (mem_insert_of_mem hi)
    rw [show x = _ from rfl,polar_flip,e,neg_add_cancel])
  rw [centre hp four.ge (fit q) all,polar_flip,neg_eq_zero] at z
  exact z

lemma five_test (red : Redundant G V) (hv : v ∈ V)
    (hw : w ∈ nbr G V v) (hy : AlgebraicGeneric (Function.update p v y))
    (m : Motion (restrict G (V.erase v)) p q) (f : Fits ((nbr G V v).erase w) p q A)
    (z : quadratic A y = 0) : y ⬝ᵥ (q w - A *ᵥ p w) = 0 := by
  have h := spoke red hv hw hy m (x := -(Aᵀ *ᵥ y))
    (by rw [polar_flip,neg_eq_zero]; exact z)
    (fun i hi => by rw [polar_flip,f i hi,neg_add_cancel]) w hw
  rw [polar_flip] at h
  rwa [dotProduct_sub,sub_eq_neg_add]

lemma dependent (red : Redundant G V) (hv : v ∈ V) (hp : AlgebraicGeneric p)
    (hw : w ∈ nbr G V v) (fit : ∀ t, Fits ((nbr G V v).erase w) p t (L t))
    (m : Motion (restrict G (V.erase v)) p q) (mr : Motion (restrict G (V.erase v)) p r) (y) :
    quadratic (L q) y * (y ⬝ᵥ residual p w L r) =
      quadratic (L r) y * (y ⬝ᵥ residual p w L q) := by
  refine vary_eq hp v ((quad_cont _).mul (dot_cont _)) ((quad_cont _).mul (dot_cont _)) ?_ y
  intro a ha
  simp only [Pi.mul_apply]
  by_cases z : quadratic (L q) a = 0
  · have u : a ⬝ᵥ residual p w L q = 0 := five_test red hv hw ha m (fit q) z
    rw [z,u,mul_zero,zero_mul]
  let t := quadratic (L r) a / quadratic (L q) a
  have k : a ⬝ᵥ residual p w L (r - t • q) = 0 :=
    five_test red hv hw ha (motion_sub m mr t) (fit _) (by
      rw [map_sub,map_smul,quad_sub,div_mul_cancel₀ _ z,sub_self])
  rw [map_sub,map_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero] at k
  rw [k]
  unfold t
  field_simp

end Rigidity.E3.Cyclic
