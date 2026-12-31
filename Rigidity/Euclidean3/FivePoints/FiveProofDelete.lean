module

public import Rigidity.Euclidean3.FivePoints.FiveProofCount

@[expose] public section

/-! Deleting one vertex and differentiating its extension equations. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G H : Graph n} {S V B : Finset (Fin n)} {p q r : Config n 4}
  {v : Fin n} {A : Mat4}

lemma ruleAt (hp : AlgebraicGeneric p) (v : Fin n) (a : Point 4)
    (q : Config n 4) (A : Mat4) :
    ∃ R : Rule, ∃ dq : Config n 4, ∃ dA : Mat4,
      R.vec (p v) a ∧ (∀ i, i ≠ v → R.vec (p i) 0) ∧
      (∀ i, R.vec (q i) (dq i)) ∧ R.mat A dA := by
  let z : (Fin n × Fin 4) ⊕ (Fin 4 × Fin 4) → ℝ :=
    Sum.elim (flat q) (fun e => A e.1 e.2)
  let w := fun i : Fin n × Fin 4 => if i.1 = v then a i.2 else 0
  obtain ⟨R,f,h⟩ := Rule.direction hp w z
  choose d e using h
  exact ⟨R,fun i k => d (.inl (i,k)),.of fun i k => d (.inr (i,k)),
    fun k => by simpa [w,flat] using f (v,k),
    fun i ne k => by simpa [w,ne,flat] using f (i,k),
    fun i k => e (.inl (i,k)),fun i k => e (.inr (i,k))⟩

lemma restrict_motion (m : Motion (restrict G V) p q) (v : Fin n) :
    Motion (restrict G (V.erase v)) p q :=
  ⟨m.1,fun i j e => m.2 i j ⟨(mem_erase.mp e.1).2,(mem_erase.mp e.2.1).2,e.2.2⟩⟩

lemma update_motion (m : Motion (restrict G (V.erase v)) p q) (x : Point 4)
    (z : p v ⬝ᵥ x = 0) (edges : ∀ i ∈ nbr G V v, p i ⬝ᵥ x + p v ⬝ᵥ q i = 0) :
    Motion (restrict G V) p (Function.update q v x) := by
  constructor
  · intro i
    by_cases e : i = v
    · subst i; simpa using z
    rw [Function.update_of_ne e,m.1]
  intro i j h
  unfold sigma
  by_cases e : i = v
  · subst i
    rw [Function.update_self,Function.update_of_ne h.2.2.ne.symm,add_comm]
    exact edges j (mem_filter.mpr h.2)
  by_cases f : j = v
  · subst j
    rw [Function.update_self,Function.update_of_ne e]
    exact edges i (mem_filter.mpr ⟨h.1,h.2.2.symm⟩)
  rw [Function.update_of_ne e,Function.update_of_ne f]
  exact m.2 i j ⟨mem_erase.mpr ⟨e,h.1⟩,mem_erase.mpr ⟨f,h.2.1⟩,h.2.2⟩

lemma extend (m : Motion (restrict G (V.erase v)) p q) (sub : nbr G V v ⊆ B)
    (f : Fits B p q A) (z : quadratic A (p v) = 0) :
    Motion (restrict G V) p (Function.update q v (-(Aᵀ *ᵥ p v))) := by
  apply update_motion m
  · rw [polar_flip,neg_eq_zero]; exact z
  intro i hi
  rw [polar_flip,f i (sub hi),neg_add_cancel]

lemma derivative_delete {R : Rule} {dq : Config n 4}
    (m : Motion (restrict G (V.erase v)) p q)
    (dp : ∀ i, i ≠ v → R.vec (p i) 0) (d : ∀ i, R.vec (q i) (dq i)) :
    Motion (restrict G (V.erase v)) p (Function.update dq v 0) := by
  constructor
  · intro i
    by_cases e : i = v
    · subst i; simp
    rw [Function.update_of_ne e]
    simpa using Rule.eqZero (Rule.dot (dp i e) (d i)) (m.1 i)
  intro i j h
  have a := (mem_erase.mp h.1).1
  have b := (mem_erase.mp h.2.1).1
  have z := Rule.eqZero (R.add (Rule.dot (dp i a) (d j)) (Rule.dot (dp j b) (d i))) (m.2 i j h)
  simpa [sigma,a,b] using z

lemma derivative_fits {R : Rule} {dq : Config n 4} {dA : Mat4} (f : Fits B p q A)
    (out : v ∉ B) (dp : ∀ i, i ≠ v → R.vec (p i) 0)
    (d : ∀ i, R.vec (q i) (dq i)) (da : R.mat A dA) :
    Fits B p (Function.update dq v 0) dA := by
  intro i hi
  have e : i ≠ v := fun eq => out (eq ▸ hi)
  simpa [e] using Rule.vecEq (d i) (Rule.mv da (dp i e)) (f i hi)

def polar (A : Mat4) (x : Point 4) := (A + Aᵀ) *ᵥ x

lemma polar_eval (A : Mat4) (x y : Point 4) :
    y ⬝ᵥ polar A x = y ⬝ᵥ A *ᵥ x + x ⬝ᵥ A *ᵥ y := by
  rw [polar,add_mulVec,dotProduct_add,mulVec_transpose,dotProduct_comm y (x ᵥ* A),← dotProduct_mulVec]

lemma diff_quad {R : Rule} {x a : Point 4} {dA : Mat4}
    (da : R.mat A dA) (dx : R.vec x a) (z : quadratic A x = 0) :
    quadratic dA x + a ⬝ᵥ polar A x = 0 := by
  have h := Rule.eqZero (Rule.dot dx (Rule.mv da dx)) z
  rw [dotProduct_add] at h
  rw [quadratic,polar_eval]
  linarith

lemma Minimal.deleted (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ V) (out : v ∉ S)
    (incl : ∀ r, Motion (restrict G V) p r → Motion (restrict H (V.erase v)) p r) :
    ∃ r, Motion (restrict H (V.erase v)) p r ∧ ¬ AffineOn S p r := by
  by_contra! no
  obtain ⟨q,m,nt⟩ := c.aff.2
  apply c.minimal _ (card_erase_lt_of_mem hv) H
  refine ⟨fun i hi => mem_erase.mpr ⟨fun e => out (e ▸ hi),c.sub hi⟩,c.size,
    ⟨no,q,incl q m,nt⟩,?_⟩
  intro D d
  apply c.bad D
  refine ⟨d.1,d.2.1,fun i hi j hj => ?_⟩
  have k := d.2.2 i hi j hj
  apply (fixed_iff_closed hp k.1).mp
  exact fun r mr => (fixed_iff_closed hp k.1).mpr k r (incl _ mr)

end Rigidity.E3.FiveProof
