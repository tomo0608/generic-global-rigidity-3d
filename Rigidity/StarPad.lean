import Rigidity.StarSolve
open Function Finset
noncomputable section
namespace Rigidity.Star
variable {V W J : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def edgeRate (g a : Point 3) : ℝ := ∑ k, a k * g k

def Joint (L : V →ₗ[ℝ] W) (D : V →ₗ[ℝ] (J → Point 3)) (g : J → Point 3) :=
  ∀ w : W, ∀ r : J → ℝ, ∃ v, L v = w ∧ ∀ j, edgeRate (g j) (D v j) = r j

def padded (e : J ↪ Fin 5) (L : V →ₗ[ℝ] W) (D : V →ₗ[ℝ] (J → Point 3)) :
    Motions where
  carrier := {a | ∃ v, L v = 0 ∧ ∀ j, a (e j) = D v j}
  zero_mem' := ⟨0,map_zero _,by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    exact ⟨u+v,by rw [map_add,hu,hv,add_zero],by intro j; simp [eu,ev]⟩
  smul_mem' := by
    rintro c a ⟨v,hv,ev⟩
    exact ⟨c • v,by rw [map_smul,hv,smul_zero],by intro j; simp [ev]⟩

variable {L : V →ₗ[ℝ] W} {D : V →ₗ[ℝ] (J → Point 3)} {g : J → Point 3}

lemma pad_joint (e : J ↪ Fin 5) (h : Joint L D g) :
    Onto (padded e L D) (extend e g (fun _ => Pi.single 0 1)) := by
  intro r
  obtain ⟨v,hv,ev⟩ := h 0 (r ∘ e)
  let aux : Direction ℝ := fun i _ => r i
  refine ⟨extend e (D v) aux,⟨v,hv,fun j => e.injective.extend_apply _ _ _⟩,?_⟩
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    unfold dotRow
    simp only [e.injective.extend_apply]
    exact ev j
  · unfold dotRow
    simp [extend_apply' _ _ i hi,aux,Pi.single_apply]

lemma unpad_joint (e : J ↪ Fin 5) (hl : Surjective L) {q : Direction ℝ}
    (ho : Onto (padded e L D) q) : Joint L D (q ∘ e) := by
  intro w r
  obtain ⟨v,rfl⟩ := hl w
  let t := fun j => r j - edgeRate (q (e j)) (D v j)
  obtain ⟨a,⟨u,hu,eu⟩,ha⟩ := ho (extend e t 0)
  refine ⟨u+v,by rw [map_add,hu,zero_add],?_⟩
  intro j
  have h : edgeRate (q (e j)) (D u j) = t j := by
    have he := congrFun ha (e j)
    unfold dotRow at he
    simp only [eu,e.injective.extend_apply] at he
    exact he
  simp only [comp_apply,map_add,Pi.add_apply,edgeRate,add_mul,sum_add_distrib]
  exact (congrArg (· + edgeRate (q (e j)) (D v j)) h).trans (sub_add_cancel _ _)

theorem replace_padded {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15) (e : J ↪ Fin 5)
    (hc : ∀ w : Point 3, ∃ v, L v = 0 ∧ ∀ j, D v j = w)
    (h : Joint L D g) {x : Config 5 3} (hx : AlgebraicGeneric x) :
    Dense {y | ∀ s : Pattern, Joint L D (power m s x y ∘ e)} := by
  have hu : FreeCenter (padded e L D) := by
    intro w
    obtain ⟨v,hv,ev⟩ := hc w
    exact ⟨v,hv,fun j => (ev j).symm⟩
  have hl : Surjective L := by
    intro w
    obtain ⟨v,hv,_⟩ := h w 0
    exact ⟨v,hv⟩
  refine Dense.mono ?_ (dense_onto lo hi hu (pad_joint e h) hx)
  intro y hy s
  exact unpad_joint e hl (hy s)
end Rigidity.Star
