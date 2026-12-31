module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadLow

@[expose] public section

/-! Twice differentiate the simultaneous extension tests. All
derivatives are taken in the original generic configuration. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad.Cluster
open FiveProof
variable {n : ℕ} {F : Form n} {G : Graph n} {S V U : Finset (Fin n)} {p q r t : Config n 4}
  {i j w a b : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4} {R : Rule}

structure Change (F : Form n) (G : Graph n) (V S U : Finset (Fin n)) (p : Config n 4) (w : Fin n)
    (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (R : Rule) (q r : Config n 4) : Prop where
  mem : r ∈ domain F G ((V \ U).erase w) S p
  value : ∀ j, j ≠ w → R.vec (q j) (r j)
  matrix : ∀ j ∈ U, R.mat (L j q) (L j r)

variable (c : Cluster F G V S U p w L)
include c

lemma simultaneous {ι : Type} [Finite ι] (Q : ι → Config n 4)
    (m : ∀ l, Q l ∈ domain F G ((V \ U).erase w) S p) (x : Point 4) :
    ∃ R : Rule, R.vec (p w) x ∧ (∀ a, a ≠ w → R.vec (p a) 0) ∧
      ∀ l, ∃ r, Change F G V S U p w L R (Q l) r := by
  obtain ⟨i,hi⟩ := c.nonempty
  have hp := (c.stars i hi).hp
  choose K f using fun l => (show Pass F S p (Q l) from (m l).2)
  let y : ι × ((Fin n × Fin 4) ⊕ (Option (Fin n) × Fin 4 × Fin 4)) → ℝ :=
    fun e => Sum.elim (flat (Q e.1)) (fun a =>
      (a.1.elim (K e.1) (fun j => L j (Q e.1))) a.2.1 a.2.2) e.2
  let v := fun i : Fin n × Fin 4 => if i.1 = w then x i.2 else 0
  obtain ⟨R,u,h⟩ := Rule.direction hp v y
  choose d e using h
  have dp (a) (ne : a ≠ w) : R.vec (p a) 0 := fun k => by simpa [v,flat,ne] using u (a,k)
  refine ⟨R,fun k => by simpa [v,flat] using u (w,k),dp,fun l => ?_⟩
  let dq : Config n 4 := fun j k => d (l,.inl (j,k))
  let dA : Option (Fin n) → Mat4 := fun a => .of fun j k => d (l,.inr (a,j,k))
  let r := Function.update dq w 0
  have dK : R.mat (K l) (dA none) := fun j k => e (l,.inr (none,j,k))
  have dL (j) : R.mat (L j (Q l)) (dA (some j)) := fun a k => e (l,.inr (some j,a,k))
  have g (j) : R.vec (Q l j) (dq j) := fun k => e (l,.inl (j,k))
  have h := derivative_delete (G := G) (V := V \ U) (q := Q l) (m l).1 dp g
  refine ⟨r,⟨h,(c.stars i hi).marked.diff c.out (f l) dp g dK⟩,
    fun j ne => by simpa [r,ne] using g j,?_⟩
  intro j hj
  have s := c.stars j hj
  have eq : L j r = dA (some j) := fits_eq hp s.four.ge (s.fit r)
    (derivative_fits (s.fit _) (notMem_erase _ _) dp g (dL j))
  rw [eq]
  exact dL j

omit c in
lemma pencil_derivative (hi : i ∈ U) (f : Change F G V S U p w L R q r)
    (dp : ∀ j, j ≠ w → R.vec (p j) 0) {x y} (dx : R.vec x y) :
    let z := pencil G V U p w L i x q
    let dz := pencil G V U p w L i x r + pencil G V U p w L i y q
    (∀ j, R.vec (z.1 j) (dz.1 j)) ∧ ∀ j, R.relate (z.2 j) (dz.2 j) := by
  intro z dz
  constructor
  · intro j
    have t := Rule.mv (f.matrix j j.property) dx
    have u := Rule.mv (f.matrix i hi) dx
    have e : dz.1 j = (L j q *ᵥ y + L j r *ᵥ x) - (L i q *ᵥ y + L i r *ᵥ x) := by
      change L j r *ᵥ x - L i r *ᵥ x + (L j q *ᵥ y - L i q *ᵥ y) = _
      abel
    rw [e]
    exact fun k => R.sub (t k) (u k)
  intro j
  have ne := (mem_erase.mp (nbr_subset j.property)).1
  have h := R.add (Rule.dot dx (f.value j ne)) (Rule.dot (dp j ne) (Rule.mv (f.matrix i hi) dx))
  rw [zero_dotProduct,add_zero,dotProduct_add] at h
  change R.relate _ (x ⬝ᵥ r j + p j ⬝ᵥ L i r *ᵥ x + (y ⬝ᵥ q j + p j ⬝ᵥ L i q *ᵥ y))
  convert h using 1 <;> first | rfl | ring

omit c in
lemma diff_equation (hi : i ∈ U) (f : Change F G V S U p w L R q t)
    {s : Config n 4} (g : Change F G V S U p w L R r s)
    (dp : ∀ j, j ≠ w → R.vec (p j) 0) (dw : R.vec (p w) (p b)) (aw : a ≠ w)
    (eq : atLabel G V U p w L i w r = atLabel G V U p w L i a q) :
    atLabel G V U p w L i w s + atLabel G V U p w L i b r = atLabel G V U p w L i a t := by
  obtain ⟨l,h⟩ := pencil_derivative hi g dp dw
  obtain ⟨k,m⟩ := pencil_derivative hi f dp (dp a aw)
  have zero : pencil G V U p w L i 0 q = 0 := by
    apply Prod.ext <;> funext j <;> simp [pencil]
  rw [zero,add_zero] at k m
  apply Prod.ext
  · funext j
    exact Rule.vecEq (l j) (k j) (congrFun (congrArg Prod.fst eq) j)
  funext j
  have u := h j
  unfold atLabel at eq
  rw [eq] at u
  exact R.unique u (m j)

def pairForm (p : Config n 4) (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (j a b : Fin n) :
    Config n 4 →ₗ[ℝ] ℝ := mixed p a b (L j) (L j)

omit c in
lemma diff_quadratic (hj : j ∈ U) (f : Change F G V S U p w L R q t)
    {s : Config n 4} (g : Change F G V S U p w L R r s)
    (dp : ∀ j, j ≠ w → R.vec (p j) 0) (dw : R.vec (p w) (p b)) (aw : a ≠ w)
    (eq : FiveProof.Star.second p w (L j) r = pairForm p L j w a q) :
    FiveProof.Star.second p w (L j) s + pairForm p L j w b r =
      pairForm p L j w a t + pairForm p L j a b q := by
  have l := Rule.dot dw (Rule.mv (g.matrix j hj) dw)
  have k := R.add (Rule.dot dw (Rule.mv (f.matrix j hj) (dp a aw)))
    (Rule.dot (dp a aw) (Rule.mv (f.matrix j hj) dw))
  change p w ⬝ᵥ L j r *ᵥ p w = p w ⬝ᵥ L j q *ᵥ p a + p a ⬝ᵥ L j q *ᵥ p w at eq
  rw [eq] at l
  have e := R.unique l k
  simp only [dotProduct_add,mulVec_zero,zero_add,zero_dotProduct,add_zero] at e
  simp only [pairForm,mixed,FiveProof.Star.second,LinearMap.coe_mk,AddHom.coe_mk,quadratic]
  linarith

lemma first_order (hi : i ∈ U) (hj : j ∈ U)
    (m : q ∈ kernelSpace F G V S U p w L i) (mr : r ∈ domain F G ((V \ U).erase w) S p)
    (e : atLabel G V U p w L i w r = atLabel G V U p w L i a q) :
    FiveProof.Star.second p w (L j) r = pairForm p L j w a q := by
  obtain ⟨R,t,h,dw,dp,d,f⟩ := c.variation m.1 (p a)
  have u := varied_pencil hi m dw dp d f
  change atLabel G V U p w L i a q = -atLabel G V U p w L i w t at u
  have k : r + t ∈ kernelSpace F G V S U p w L i := by
    refine ⟨Submodule.add_mem _ mr h,?_⟩
    change atLabel G V U p w L i w (r + t) = 0
    rw [map_add,e,u,neg_add_cancel]
  have z := zero_quad (show q ∈ ready F G V S U p w L i by rwa [← c.kernel_ready hi]) hj
  have x := diff_quad (f j hj) dw z
  rw [polar_eval] at x
  have y := zero_quad (show r + t ∈ ready F G V S U p w L i by rwa [← c.kernel_ready hi]) hj
  rw [map_add,quadratic,add_mulVec,dotProduct_add] at y
  simp only [FiveProof.Star.second,pairForm,mixed,LinearMap.coe_mk,AddHom.coe_mk,quadratic]
  unfold quadratic at x
  linarith

end Rigidity.E3.Bad.Cluster
