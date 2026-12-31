module

public import Rigidity.Euclidean3.Elimination.StarFlex

@[expose] public section

/-! Evaluation and differentiation in a common subfield of the reals.
These first-order computations never require genericity of a competitor. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {K : IntermediateField ℚ ℝ} {D : Differential K}
  {a b da db : ℝ} {x y dx dy : Point 3}

def Jet {K : IntermediateField ℚ ℝ} (D : Differential K) (x dx : ℝ) :=
  ∃ t : K, t.val = x ∧ (D.deriv t).val = dx

def Jet3 {K : IntermediateField ℚ ℝ} (D : Differential K) (x dx : Point 3) :=
  ∀ k, Jet D (x k) (dx k)

lemma Jet.unique (h : Jet D a da) (g : Jet D a db) : da = db := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := g
  rw [show s = t from Subtype.ext (hs.trans ht.symm)]

lemma Jet.sub (h : Jet D a da) (g : Jet D b db) : Jet D (a-b) (da-db) := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  exact ⟨s-t,rfl,by rw [map_sub]; rfl⟩

lemma Jet.mul (h : Jet D a da) (g : Jet D b db) : Jet D (a*b) (a*db+da*b) := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  exact ⟨s*t,rfl,by rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm t]; rfl⟩

lemma Jet.sum {ι : Type} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, Jet D (f i) (g i)) : Jet D (∑ i, f i) (∑ i, g i) := by
  choose z e d using h
  refine ⟨∑ i, z i,?_,?_⟩
  · simp [IntermediateField.coe_sum,e]
  rw [map_sum]
  simp [IntermediateField.coe_sum,d]

lemma Jet3.sub (h : Jet3 D x dx) (g : Jet3 D y dy) : Jet3 D (x-y) (dx-dy) :=
  fun k => (h k).sub (g k)

lemma Jet3.dot (h : Jet3 D x dx) (g : Jet3 D y dy) :
    Jet D (x ⬝ᵥ y) (x ⬝ᵥ dy + dx ⬝ᵥ y) := by
  unfold dotProduct
  rw [← sum_add_distrib]
  exact Jet.sum fun k => (h k).mul (g k)

lemma Jet3.distance (h : Jet3 D x dx) (g : Jet3 D y dy) :
    Jet D (sq x y) (2 * ((x-y) ⬝ᵥ (dx-dy))) := by
  have d := (h.sub g).dot (h.sub g)
  rw [dotProduct_comm (dx-dy) (x-y),← two_mul] at d
  simpa only [sq,measure_sq,dotProduct,Pi.sub_apply,pow_two] using d

lemma vertex_jet {p : Config n 3} (hp : AlgebraicGeneric p) (q : Config n 3)
    (v : Fin n) (k : Fin 3) (z : Point 3) :
    ∃ K : IntermediateField ℚ ℝ, ∃ D : Differential K, ∃ u : Config n 3, ∃ dz : Point 3,
      (∀ i, Jet3 D (p i) (if i = v then Pi.single k 1 else 0)) ∧
      (∀ i, Jet3 D (q i) (u i)) ∧ Jet3 D z dz := by
  let w : Fin n × Fin 3 → ℚ := fun e => if e.1 = v ∧ e.2 = k then 1 else 0
  let b : (Fin n × Fin 3) ⊕ Fin 3 → ℝ := Sum.elim (flat q) z
  obtain ⟨K,D,hp',hb⟩ := extend_derivation hp w b
  choose t a using hb
  refine ⟨K,D,(fun i j => (D.deriv (t (.inl (i,j)))).val),
    (fun j => (D.deriv (t (.inr j))).val),?_,fun i j => ⟨_,a (.inl (i,j)),rfl⟩,
      fun j => ⟨_,a (.inr j),rfl⟩⟩
  intro i j
  obtain ⟨s,eq,h⟩ := hp' (i,j)
  exact ⟨s,eq,by rw [h]; by_cases hi : i = v <;> simp [w,hi,Pi.single_apply,apply_ite]⟩

end Rigidity.E3
