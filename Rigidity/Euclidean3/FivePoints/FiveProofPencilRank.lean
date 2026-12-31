module

public import Rigidity.Euclidean3.FivePoints.FiveProofPencil

@[expose] public section

/-! Dimension bounds for the pencil of extension tests. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof

lemma map_null {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (A : Submodule ℝ X) (f : X →ₗ[ℝ] Y) :
    finrank ℝ (A.map f) + finrank ℝ (A ⊓ LinearMap.ker f : Submodule ℝ X) = finrank ℝ A := by
  have h := (f.comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    (Submodule.equivMapOfInjective A.subtype A.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype] at h
  exact h

lemma finite_cut {ι X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (A : Submodule ℝ X) (f : ι → X →ₗ[ℝ] Y) (T : Finset ι) :
    ∃ B ≤ A, (∀ x ∈ B, ∀ j ∈ T, f j x = 0) ∧
      finrank ℝ A ≤ finrank ℝ B + ∑ j ∈ T, finrank ℝ (A.map (f j)) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,by simp,by simp⟩
  | @insert i T out ih =>
    obtain ⟨B,inc,z,k⟩ := ih
    refine ⟨B ⊓ LinearMap.ker (f i),inf_le_left.trans inc,fun x hx j hj => ?_,?_⟩
    · rcases mem_insert.mp hj with rfl|h
      · exact hx.2
      exact z _ hx.1 j h
    have t := map_null B (f i)
    have l := Submodule.finrank_mono (Submodule.map_mono (f := f i) inc)
    rw [sum_insert out]
    omega

namespace Cluster
variable {n : ℕ} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {i w : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}

def imageAt (G : Graph n) (V S U : Finset (Fin n)) (p : Config n 4)
    (w : Fin n) (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (i : Fin n) :=
  (domain G ((V \ U).erase w) S p).map (pencil G V U p w L i (p w))

variable (c : Cluster G V S U p w L)
include c

lemma rank_total (jt : Source.jt44) (_hi : i ∈ U) :
    finrank ℝ (imageAt G V S U p w L i) + finrank ℝ (kernelSpace G V S U p w L i) ≤
      finrank ℝ (cliqueSpace ((V \ U).erase w) p) + 9 := by
  unfold imageAt kernelSpace
  rw [map_null]
  exact c.bottom jt

lemma rank_three (jt : Source.jt44) (hi : i ∈ U) :
    finrank ℝ (imageAt G V S U p w L i) ≤ 3 := by
  have a := c.rank_total jt hi
  have b := c.ready_lower jt hi
  have t := Submodule.finrank_mono (show ready G V S U p w L i ≤ kernelSpace G V S U p w L i
    from inf_le_left)
  omega

lemma rank_full (jt : Source.jt44) (hi : i ∈ U)
    (big : 3 ≤ finrank ℝ (imageAt G V S U p w L i)) :
    kernelSpace G V S U p w L i = ready G V S U p w L i := by
  have a := c.rank_total jt hi
  have b := c.ready_lower jt hi
  have sub : ready G V S U p w L i ≤ kernelSpace G V S U p w L i := inf_le_left
  have t := Submodule.finrank_mono sub
  exact (Submodule.eq_of_le_of_finrank_eq sub (by omega)).symm

lemma variation (_jt : Source.jt44) (m : q ∈ domain G ((V \ U).erase w) S p) (x : Point 4) :
    ∃ (R : Rule) (r : Config n 4), r ∈ domain G ((V \ U).erase w) S p ∧
      R.vec (p w) x ∧ (∀ j, j ≠ w → R.vec (p j) 0) ∧
      (∀ j, j ≠ w → R.vec (q j) (r j)) ∧ ∀ j ∈ U, R.mat (L j q) (L j r) := by
  obtain ⟨i,hi⟩ := c.nonempty
  have s := c.stars i hi
  obtain ⟨K,f⟩ := (show AffineOn S p q from m.2)
  let A : Option (Fin n) → Mat4 := fun a => a.elim K (fun j => L j q)
  obtain ⟨R,dq,dA,da,dv,dp,d⟩ := all_rules s.hp w x q A
  let r := Function.update dq w 0
  have h := derivative_delete (G := G) (V := V \ U) (q := q) m.1 dp d
  refine ⟨R,r,⟨h,⟨dA none,derivative_fits f c.out dp d (da none)⟩⟩,
    dv,dp,fun j ne => by simpa [r,ne] using d j,?_⟩
  intro j hj
  have t := c.stars j hj
  have eq : L j r = dA (some j) := fits_eq s.hp t.four.ge (t.fit r)
    (derivative_fits (t.fit q) (notMem_erase _ _) dp d (da (some j)))
  rw [eq]
  exact da (some j)

omit c in
lemma agree (m : q ∈ kernelSpace G V S U p w L i) (j) (hj : j ∈ U) :
    L j q *ᵥ p w = L i q *ᵥ p w := by
  have z : pencil G V U p w L i (p w) q = 0 := m.2
  exact sub_eq_zero.mp (congrFun (congrArg Prod.fst z) ⟨j,hj⟩)

omit c in
lemma edge (m : q ∈ kernelSpace G V S U p w L i) (b : nbr G (V \ U) w) :
    p w ⬝ᵥ q b + p b ⬝ᵥ L i q *ᵥ p w = 0 := by
  have z : pencil G V U p w L i (p w) q = 0 := m.2
  exact congrFun (congrArg Prod.snd z) b

omit c in
lemma varied_pencil (hi : i ∈ U) (m : q ∈ kernelSpace G V S U p w L i)
    {x : Point 4} {R : Rule} (dv : R.vec (p w) x) (dp : ∀ j, j ≠ w → R.vec (p j) 0)
    (d : ∀ j, j ≠ w → R.vec (q j) (r j)) (h : ∀ j ∈ U, R.mat (L j q) (L j r)) :
    pencil G V U p w L i x q = -pencil G V U p w L i (p w) r := by
  apply Prod.ext
  · funext j
    have a := Rule.vecEq (Rule.mv (h j j.property) dv) (Rule.mv (h i hi) dv)
      (agree m j j.property)
    change L j q *ᵥ x - L i q *ᵥ x = -(L j r *ᵥ p w - L i r *ᵥ p w)
    rw [eq_neg_iff_add_eq_zero]
    linear_combination (norm := abel) a
  funext b
  have ne := (mem_erase.mp (nbr_subset b.property)).1
  have z := Rule.eqZero (R.add (Rule.dot dv (d b ne)) (Rule.dot (dp b ne)
    (Rule.mv (h i hi) dv))) (edge m b)
  rw [zero_dotProduct,add_zero,dotProduct_add] at z
  change x ⬝ᵥ q b + p b ⬝ᵥ L i q *ᵥ x = -(p w ⬝ᵥ r b + p b ⬝ᵥ L i r *ᵥ p w)
  linarith

lemma image_sub (jt : Source.jt44) (hi : i ∈ U) (x : Point 4) :
    (kernelSpace G V S U p w L i).map (pencil G V U p w L i x) ≤ imageAt G V S U p w L i := by
  rintro _ ⟨q,m,rfl⟩
  obtain ⟨R,r,a,dv,dp,d,h⟩ := c.variation jt m.1 x
  exact ⟨-r,Submodule.neg_mem _ a,by rw [map_neg,varied_pencil hi m dv dp d h]⟩

end Cluster
end Rigidity.E3.FiveProof
