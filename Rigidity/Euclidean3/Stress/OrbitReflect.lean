module

public import Rigidity.Euclidean3.Stress.OrbitBasic

@[expose] public section

/-! Householder transformations put any prescribed three rows in lower
triangular form, including configurations with a zero pivot. -/
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace Rigidity.E3.Orbit
variable {n : ℕ} {V : Finset (Fin n)} {p q : Config n 3} {X : Set (Config n 3)}

def reflect (u : Point 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - Matrix.of fun i j => (2 / (u ⬝ᵥ u) * u i) * u j

lemma reflect_apply (u x : Point 3) :
    reflect u *ᵥ x = x - (2 / (u ⬝ᵥ u) * (u ⬝ᵥ x)) • u := by
  rw [reflect,sub_mulVec,one_mulVec]
  congr 1
  funext i
  simp only [mulVec,of_apply,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma reflect_orth (u : Point 3) : (reflect u)ᵀ * reflect u = 1 := by
  have sy : (reflect u)ᵀ = reflect u := by
    rw [reflect,transpose_sub,transpose_one]
    congr 1
    ext i j
    simp only [transpose_apply,of_apply]
    ring
  rw [sy]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,reflect_apply,reflect_apply,one_mulVec]
  by_cases nz : u = 0
  · simp [nz]
  have nn : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp nz
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,
    show 2 / (u ⬝ᵥ u) * (u ⬝ᵥ Pi.single i 1) * (u ⬝ᵥ u) = 2 * (u ⬝ᵥ Pi.single i 1)
      from by rw [mul_right_comm,div_mul_cancel₀ _ nn]]
  rw [show ∀ a : ℝ, a - 2 * a = -a from fun a => by ring,mul_neg,neg_smul,sub_neg_eq_add,
    sub_add_cancel]

lemma Stable.match_row (rot : Stable X) (m : p ∈ X) (a : Fin n) (w : Point 3)
    (len : p a ⬝ᵥ p a = w ⬝ᵥ w) :
    ∃ y ∈ X, gram y = gram p ∧ y a = w ∧
      ∀ i, (p a - w) ⬝ᵥ p i = 0 → y i = p i := by
  by_cases eq : p a = w
  · exact ⟨p,m,rfl,eq,fun _ _ => rfl⟩
  let u := p a - w
  have nz : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr eq)
  have h : 2 * (u ⬝ᵥ p a) = u ⬝ᵥ u := by
    simp only [u,sub_dotProduct,dotProduct_sub,dotProduct_comm w (p a)]
    linarith
  refine ⟨_,rot _ m _ (reflect_orth u),gram_orthogonal _ (reflect_orth u) p,?_,?_⟩
  · rw [reflect_apply,div_mul_eq_mul_div,h,div_self nz,one_smul]
    exact sub_sub_cancel _ _
  intro i z
  change u ⬝ᵥ p i = 0 at z
  rw [reflect_apply,z,mul_zero,zero_smul,sub_zero]

lemma Stable.first (rot : Stable X) (m : p ∈ X) (a : Fin n) :
    ∃ y ∈ X, gram y = gram p ∧ y a 1 = 0 ∧ y a 2 = 0 ∧ 0 ≤ y a 0 ∧
      (p a 0 ≠ 0 → 0 < y a 0) := by
  let s := (p a 0)^2 + (p a 1)^2 + (p a 2)^2
  have hs : 0 ≤ s := by unfold s; positivity
  obtain ⟨y,m',g,e,_⟩ := rot.match_row m a ![Real.sqrt s,0,0] (by
    simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      mul_zero,add_zero,← pow_two,Real.sq_sqrt hs]
    all_goals simp [s])
  refine ⟨y,m',g,by rw [e]; rfl,by rw [e]; rfl,?_,?_⟩
  · rw [e]; exact Real.sqrt_nonneg _
  intro nz
  rw [e]
  exact Real.sqrt_pos_of_pos (by unfold s; positivity)

lemma Stable.second (rot : Stable X) (m : p ∈ X) (a b : Fin n)
    (a1 : p a 1 = 0) (a2 : p a 2 = 0) :
    ∃ y ∈ X, gram y = gram p ∧ y a = p a ∧ y b 2 = 0 ∧ 0 ≤ y b 1 ∧
      (p b 1 ≠ 0 → 0 < y b 1) := by
  let s := (p b 1)^2 + (p b 2)^2
  have hs : 0 ≤ s := by unfold s; positivity
  obtain ⟨y,m',g,e,fix⟩ := rot.match_row m b ![p b 0,Real.sqrt s,0] (by
    simp [dotProduct,Fin.sum_univ_three,← pow_two,Real.sq_sqrt hs,s,add_assoc])
  refine ⟨y,m',g,fix a (by simp [dotProduct,Fin.sum_univ_three,a1,a2]),by rw [e]; rfl,?_,?_⟩
  · rw [e]; exact Real.sqrt_nonneg _
  intro nz
  rw [e]
  exact Real.sqrt_pos_of_pos (by unfold s; positivity)

lemma Stable.third (rot : Stable X) (m : p ∈ X) (a b c : Fin n)
    (a2 : p a 2 = 0) (b2 : p b 2 = 0) :
    ∃ y ∈ X, gram y = gram p ∧ y a = p a ∧ y b = p b ∧ 0 ≤ y c 2 ∧
      (p c 2 ≠ 0 → 0 < y c 2) := by
  obtain ⟨y,m',g,e,fix⟩ := rot.match_row m c ![p c 0,p c 1,|p c 2|] (by
    simp [dotProduct,Fin.sum_univ_three,← pow_two])
  refine ⟨y,m',g,fix a (by simp [dotProduct,Fin.sum_univ_three,a2]),
    fix b (by simp [dotProduct,Fin.sum_univ_three,b2]),?_,?_⟩
  · rw [e]; exact abs_nonneg _
  intro nz
  rw [e]
  exact abs_pos.mpr nz

end Rigidity.E3.Orbit
