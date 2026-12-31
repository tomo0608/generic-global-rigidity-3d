module

public import Rigidity.Euclidean3.Stress.StressJet

@[expose] public section

/-! Turn an arbitrary linear functional on squared edge lengths
into its symmetric, supported, zero-row-sum matrix. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)}
  {M : StressMatrix n} {x y : Fin n → ℝ}

abbrev Data (G : Graph n) (V : Finset (Fin n)) := Edge (restrict G V) → ℝ

def product (G : Graph n) (V : Finset (Fin n)) (x y : Fin n → ℝ) : Data G V :=
  fun e => (x (src e) - x (dst e)) * (y (src e) - y (dst e))

def edgeForm (L : Data G V →ₗ[ℝ] ℝ) : StressMatrix n :=
  .of fun i j => L (product G V (Pi.single i 1) (Pi.single j 1))

lemma edgeForm_mul (L : Data G V →ₗ[ℝ] ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (edgeForm L *ᵥ x) i = L (product G V (Pi.single i 1) x) := by
  have e : product G V (Pi.single i 1) x =
      ∑ j, x j • product G V (Pi.single i 1) (Pi.single j 1) := by
    funext b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,product]
    simp_rw [mul_left_comm (x _) ((Pi.single i 1 : Fin n → ℝ) (src b) - (Pi.single i 1 : Fin n → ℝ) (dst b)),← mul_sum]
    simp [Pi.single_apply,mul_sub,mul_ite,sum_sub_distrib]
  rw [e,map_sum]
  simp [mulVec,dotProduct,edgeForm,mul_comm]

lemma edgeForm_eval (L : Data G V →ₗ[ℝ] ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ edgeForm L *ᵥ y = L (product G V x y) := by
  have e : product G V x y = ∑ j, x j • product G V (Pi.single j 1) y := by
    funext b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,product,← mul_assoc,← sum_mul]
    simp [Pi.single_apply,mul_sub,mul_ite,sum_sub_distrib]
  rw [e,map_sum]
  simp [dotProduct,edgeForm_mul]

lemma edgeForm_stress (L : Data G V →ₗ[ℝ] ℝ) : Stress G V 0 (edgeForm L) := by
  refine ⟨?_,?_,?_,fun k => (edgeForm L).mulVec_zero⟩
  · apply Matrix.ext
    intro i j
    simp only [transpose_apply,edgeForm,of_apply]
    congr 1
    ext
    exact mul_comm _ _
  · intro i j nz
    by_contra bad
    have a : product G V (Pi.single i 1) (Pi.single j 1) = 0 := by
      funext e
      have k : (restrict G V).Adj (src e) (dst e) := e.property.2
      by_cases s : src e = i ∨ dst e = i
      · by_cases t : src e = j ∨ dst e = j
        · exfalso
          rcases s with rfl|rfl <;> rcases t with rfl|rfl <;>
            apply bad <;> first | exact ⟨k.1,k.1,.inl rfl⟩ | exact ⟨k.2.1,k.2.1,.inl rfl⟩ |
              exact ⟨k.1,k.2.1,.inr k.2.2⟩ | exact ⟨k.2.1,k.1,.inr k.2.2.symm⟩
        simp [product,Pi.single_apply,(not_or.mp t).1,(not_or.mp t).2]
      simp [product,Pi.single_apply,(not_or.mp s).1,(not_or.mp s).2]
    exact nz (by simp [edgeForm,a])
  funext i
  rw [edgeForm_mul,show product G V (Pi.single i 1) (fun _ => 1) = 0 by ext; simp [product],
    map_zero]
  rfl

lemma dot_repr {ι : Type} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ y : ι → ℝ, ∀ x, L x = y ⬝ᵥ x := by
  refine ⟨fun i => L (Pi.single i 1),fun x => ?_⟩
  have e : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
    ext; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    L x = L (∑ i, x i • (Pi.single i 1 : ι → ℝ)) := by rw [e]
    _ = _ := by simp [map_sum,dotProduct,mul_comm]

lemma symmetric_range (sym : M.IsSymm) (orth : ∀ y, M *ᵥ y = 0 → y ⬝ᵥ x = 0) :
    ∃ w, M *ᵥ w = x := by
  suffices x ∈ LinearMap.range M.mulVecLin from this
  by_contra out
  obtain ⟨L,h,z⟩ := Star.separator out
  obtain ⟨y,hy⟩ := dot_repr L
  have k : M *ᵥ y = 0 := by
    funext i
    have a := z _ (LinearMap.mem_range_self M.mulVecLin (Pi.single i 1))
    rw [hy,mulVecLin_apply,dotProduct_mulVec,← mulVec_transpose,sym.eq,dotProduct_single,
      mul_one] at a
    exact a
  rw [hy,orth _ k] at h
  exact zero_ne_one h

end Rigidity.E3.GHT
