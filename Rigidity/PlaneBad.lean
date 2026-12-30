import Rigidity.PlaneRecovery
import Rigidity.Critical
open Set
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ}

lemma RelationExp.allFinite {α : Type} [Fintype α]
    {R : α → Config n d → Config n d → Prop} (h : ∀ i, RelationExp p (R i)) :
    RelationExp p (fun x y => ∀ i, R i x y) := by
  have aux (S : Finset α) : RelationExp p (fun x y => ∀ i ∈ S, R i x y) := by
    induction S using Finset.induction_on with
    | empty => exact fun _ _ _ => ⟨.eq .exponent .exponent,by simp [Formula.holds]⟩
    | @insert i S hi ih =>
      intro ι a b
      obtain ⟨φ,hφ⟩ := h i ι a b
      obtain ⟨ψ,hψ⟩ := ih ι a b
      exact ⟨.conj φ ψ,by simp [Formula.holds,hφ,hψ]⟩
  simpa using aux Finset.univ

lemma matches_exp (hp : 1 < p) (σ : Equiv.Perm (Fin d)) :
    RelationExp p (fun x y => Matches G p x y σ) := by
  unfold Matches
  apply RelationExp.allFinite
  intro k
  apply RelationExp.allFinite
  intro i
  apply RelationExp.allFinite
  intro j
  intro ι a b
  by_cases adj : G.Adj i j
  · let A : Term ι := .add (.var (a i (σ k))) (.neg (.var (a j (σ k))))
    let B : Term ι := .add (.var (b i k)) (.neg (.var (b j k)))
    refine ⟨.neg (.conj (.neg (.eq B A)) (.neg (.eq B (.neg A)))),fun u => ?_⟩
    simp only [adj,true_implies,Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _)
      (show p ≠ 0 by linarith), abs_eq_abs, Formula.holds,A,B,Term.eval,sub_eq_add_neg]
    tauto
  · exact ⟨.eq .exponent .exponent,by simp [adj,Formula.holds]⟩

def BadFiber (G : Graph n) (p : ℝ) (x : Config n d) :=
  ∃ y, measurements G p x = measurements G p y ∧ ¬ ∃ σ, Matches G p x y σ

theorem bad_interior (hp : 1 < p) {x : Config n d} (hx : PGeneric p x)
    (bad : BadFiber G p x) : (interior {z : Config n d | BadFiber G p z}).Nonempty := by
  refine RelationExp.interior (R := fun z y => measurements G p z = measurements G p y ∧
    ¬ ∃ σ, Matches G p z y σ) ?_ hx bad
  intro ι a b
  obtain ⟨φ,hφ⟩ := same_def (G := G) hp ι a b
  have h : RelationExp p (fun z y : Config n d => ∀ σ, ¬ Matches G p z y σ) := by
    apply RelationExp.allFinite
    intro σ θ c e
    obtain ⟨ψ,hψ⟩ := matches_exp (G := G) hp σ θ c e
    exact ⟨.neg ψ,by simp [Formula.holds,hψ]⟩
  obtain ⟨ψ,hψ⟩ := h ι a b
  exact ⟨.conj φ ψ,by simp [Formula.holds,hφ,hψ]⟩

theorem global_of_empty_bad (hp : 1 < p) {x : Config n 2} (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (empty : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 →
      interior {z : Config n 2 | BadFiber C p z} = ∅) : Global G p x := by
  apply global_of_circuit_recovery hp hx two red
  intro C sub cir y eq
  by_contra fail
  have bad : BadFiber C p x := ⟨y,funext fun e => eq _ _ e.property.2, fail⟩
  exact (bad_interior hp hx bad).ne_empty (empty C sub cir)
end Rigidity

open Filter Topology
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ}

/-- Local selection of a competing pair over an arbitrary open set of failures. -/
def SelectBranch (G : Graph n) (p : ℝ) :=
  ∀ U : Set (Config n 2), IsOpen U → U.Nonempty → U ⊆ {z | BadFiber G p z} →
    ∃ (H : Config n 2 → Config n 2) (y : Config n 2), H y ∈ U ∧
      Branch G p H y ∧ ¬ ∃ σ, Matches G p (H y) y σ

theorem empty_bad_of_selection (hp : 1 < p) (e : Edge G)
    (select : SelectBranch G p)
    (dense : Dense (interior {z : Config n 2 | Saturated G p z ∧ GoodStress G p z})) :
    interior {z : Config n 2 | BadFiber G p z} = ∅ := by
  let S := {z : Config n 2 | Saturated G p z ∧ GoodStress G p z}
  let U := interior {z : Config n 2 | BadFiber G p z}
  by_contra ne
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr ne
  have freq : ∃ᶠ z in 𝓝 x, z ∈ interior S := mem_closure_iff_frequently.mp (dense x)
  obtain ⟨z,hz,hu⟩ := (freq.and_eventually (isOpen_interior.eventually_mem hx)).exists
  obtain ⟨H,y,hy,b,fail⟩ := select (interior S ∩ U) (isOpen_interior.inter isOpen_interior)
    ⟨z,hz,hu⟩ (fun _ h => interior_subset h.2)
  obtain ⟨A,dA,_⟩ := b.1.self_of_nhds
  apply fail
  apply branch_recovery hp b (interior_subset hy.1).1 e
  filter_upwards [dA.continuousAt.tendsto.eventually
    (mem_interior_iff_mem_nhds.mp hy.1)] with w hw
  exact hw.2
end Rigidity.Plane
