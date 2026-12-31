module

public import Rigidity.Euclidean3.Stress.Stress
public import Rigidity.Euclidean3.Stress.Parity

@[expose] public section

/-! Rotation orbits on a compact fiber. A slice cuts out the three
infinitesimal rotations by three linear equations. -/
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace Rigidity.E3

def OrbitSlice {n : ℕ} (X : Set (Config n 3)) : Prop :=
  ∀ x (hx : x ∈ X), ∀ A : Config n 3 →ₗ[ℝ] Point 3,
    (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ = -Q → A (fun i => Q *ᵥ x i) = 0 → Q = 0) →
    LineChart (⟨x,hx,rfl⟩ : {y : Config n 3 | y ∈ X ∧ A y = A x})

namespace Orbit
variable {n : ℕ} {V : Finset (Fin n)} {p q : Config n 3} {X : Set (Config n 3)}

def gram (p : Config n 3) : Fin n → Fin n → ℝ :=
  fun i j => p i ⬝ᵥ p j

lemma gram_continuous : Continuous (gram (n := n)) := by
  unfold gram dotProduct
  fun_prop

def Stable (X : Set (Config n 3)) :=
  ∀ x ∈ X, ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → (fun i => Q *ᵥ x i) ∈ X

lemma gram_orthogonal (Q : Matrix (Fin 3) (Fin 3) ℝ) (h : Qᵀ * Q = 1) (x : Config n 3) :
    gram (fun i => Q *ᵥ x i) = gram x := by
  funext i j
  simp only [gram]
  rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h,one_mulVec,
    dotProduct_comm]

end Orbit
end Rigidity.E3
