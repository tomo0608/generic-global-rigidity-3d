module

public import Rigidity.Euclidean3.Stress.GaleRank

@[expose] public section

/-! Lift the four coordinate columns through a polynomial family of
Gale matrices. Normalization rescales the stress by a congruence. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.Gale
variable {n : ℕ} {κ : Type} [Fintype κ] {G : Graph n} {V : Finset (Fin n)}
  {M : StressMatrix n} {p : Config n 3}

lemma lift_kernel [DecidableEq κ] (s : Stress G V p M)
    (Z : Matrix (Fin n) κ P) (hi : Function.Injective (Z.map (ev 0)).mulVec)
    (ker : ∀ x, M *ᵥ x = 0 → (Z.map (ev 0))ᵀ *ᵥ x = 0) :
    ∃ Y : Fin n → Fin 4 → P, specialize Y 0 = homogenize p 1 ∧
      ∀ k, Zᵀ *ᵥ (fun i => Y i k) = 0 := by
  let v := homogenize p 1
  have a (k : Fin 4) : M *ᵥ (fun i => v i k) = 0 := by
    cases k using Fin.cases with
    | zero => simpa [v] using s.constant
    | succ j => simpa [v] using s.coordinate j
  have sur : ∃ R : Matrix (Fin n) κ ℝ, Zᵀ.map (ev 0) * R = 1 := by
    apply right_inv
    rwa [transpose_map,transpose_transpose]
  have h (k : Fin 4) := lift_vector Zᵀ (fun i => v i k) sur
    (by rw [transpose_map]; exact ker _ (a k))
  choose y eq z using h
  exact ⟨fun i k => y k i,funext fun i => funext fun k => congrFun (eq k) i,z⟩

def scaled (N : Matrix (Fin n) (Fin n) P) (Y : Fin n → Fin 4 → P) :=
  let D := diagonal (fun i => Y i 0)
  D * N * D

lemma scaled_map (N : Matrix (Fin n) (Fin n) P) (Y : Fin n → Fin 4 → P)
    (t : ℝ) {b : Fin n → ℝ} (y : specialize Y t = homogenize p b) :
    (scaled N Y).map (ev t) = diagonal b * N.map (ev t) * diagonal b := by
  have d : (diagonal (fun i => Y i 0)).map (ev t) = diagonal b := by
    ext i j
    by_cases e : i = j
    · subst j
      simp only [Matrix.map_apply,diagonal_apply_eq]
      change specialize Y t i 0 = _
      rw [y,hom_zero]
    simp [diagonal_apply,e]
  simp only [scaled,Matrix.map_mul,d]

lemma scaled_stress {N : StressMatrix n} (sym : N.IsSymm)
    (support : ∀ i j, N i j ≠ 0 → i ∈ V ∧ j ∈ V ∧ (i = j ∨ G.Adj i j))
    {b : Fin n → ℝ} (z : ∀ k, N *ᵥ (fun i => homogenize p b i k) = 0) :
    Stress G V p (diagonal b * N * diagonal b) := by
  have diag : (diagonal b)ᵀ = diagonal b := diagonal_transpose _
  refine ⟨?_,?_,?_,?_⟩
  · show (diagonal b * N * diagonal b)ᵀ = _
    rw [transpose_mul,transpose_mul,diag,sym.eq,Matrix.mul_assoc]
  · intro i j k
    apply support
    intro h
    exact k (by rw [mul_diagonal,diagonal_mul,h,mul_zero,zero_mul])
  · have h := z 0
    simp only [hom_zero] at h
    rw [← mulVec_mulVec,← mulVec_mulVec,show diagonal b *ᵥ (fun _ => 1) = b by
      ext i; simp [mulVec_diagonal],h,mulVec_zero]
  intro k
  have h := z k.succ
  simp only [hom_succ] at h
  rw [← mulVec_mulVec,← mulVec_mulVec,
    show diagonal b *ᵥ (fun i => p i k) = (fun i => b i * p i k) by
      ext i; simp [mulVec_diagonal],h,mulVec_zero]

end Rigidity.E3.Gale
