module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTangents

@[expose] public section

/-! For each of the two motions the variations of the two extension
tests span the plane. This lets us lift any motion modulo K to a
directional derivative at either of the two chosen motions. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G H : Graph n} {S V T D : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j c : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d
lemma no_factor (m : q ∈ d.K) (live : Live G V p q u v)
    (A B : Point 4) (e : ∀ x, quadratic (d.L q) x = (x ⬝ᵥ A) * (x ⬝ᵥ B)) : False := by
  have z (i) (hi : i ∈ Y₁) : quadratic (d.L q) (p i) = 0 := by
    rw [quadratic,← d.s.fit q i hi]; exact vertex m.1 i
  have pair (i) (hi : i ∈ Y₁) (j) (hj : j ∈ Y₁) (ne : i ≠ j)
      (h : quadratic (d.L q) (p i + p j) = 0) : False := by
    apply live i hi j hj ne
    rw [sigma,d.s.fit q _ hi,d.s.fit q _ hj]
    have a := z i hi
    have b := z j hj
    simp only [quadratic,mulVec_add,add_dotProduct,dotProduct_add] at h a b
    linarith
  let P := fun i => p i ⬝ᵥ A = 0
  have count := card_filter_add_card_filter_not (s := Y₁) P
  rw [d.s.four] at count
  by_cases h : 1 < ((Y₁).filter P).card
  · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h
    apply pair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
    rw [e,add_dotProduct,(show p i ⬝ᵥ A = 0 from (mem_filter.mp hi).2),
      (show p j ⬝ᵥ A = 0 from (mem_filter.mp hj).2),add_zero,zero_mul]
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp
    (show 1 < ((Y₁).filter fun i => ¬ P i).card by omega)
  have other (k) (hk : k ∈ (Y₁).filter fun i => ¬ P i) : p k ⬝ᵥ B = 0 := by
    obtain ⟨u,v⟩ := mem_filter.mp hk
    exact (mul_eq_zero.mp ((e (p k)).symm.trans (z k u))).resolve_left v
  apply pair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
  rw [e,add_dotProduct,add_dotProduct,other _ hi,other _ hj,add_zero,mul_zero]


omit d in
def Transverse (d : Six G V S p u v a ℓ M) (q : Config n 4) : Prop :=
  q ∈ d.K ∧ d.alpha q ≠ 0 ∧ ∀ t : ℝ, polar (d.L q) (p v) ≠ t • d.alpha q

lemma transverse (m : q ∈ d.K) (live : Live G V p q u v)
    (stay : ∀ (R : Rule) r, (∀ i, i ≠ v → R.vec (p i) 0) → d.Change R q r → r ∈ d.K →
      ∃ t : ℝ, r - t • q ∈ C₁) : d.Transverse q := by
  have nz : d.alpha q ≠ 0 := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (Y₁).card by rw [d.s.four]; decide)
    exact fun e => live _ hi _ hj ne (d.vanish (d.alpha_kernel m e) (old _ hi) (old _ hj))
  refine ⟨m,nz,fun a h => ?_⟩
  let b := d.alpha q
  let z := (b ⬝ᵥ b)⁻¹ • b
  have eq : z ⬝ᵥ b = 1 := by
    rw [show z = _ from rfl,smul_dotProduct,smul_eq_mul,
      inv_mul_cancel₀ (show b ⬝ᵥ b ≠ 0 from fun u => nz (Four.dot_self_zero u))]
  suffices plane : ∀ y, y ⬝ᵥ b = 0 → quadratic (d.L q) y = 0 by
    obtain ⟨s,e⟩ := Five.factor (d.L q) b z eq plane
    exact d.no_factor m live b s (fun y => by rw [e,dotProduct_comm s y])
  intro x hx
  obtain ⟨R,_,dv,dp,_,c⟩ := d.move (fun _ : Unit => q) (fun _ => m.1) x (fun _ : Unit => (0:ℝ))
  obtain ⟨r,f⟩ := c ()
  have g := Rule.eqZero (Rule.dot dv f.da) (d.alpha_zero m)
  have k := diff_quad f.dy dv (d.quadratic_zero m)
  change x ⬝ᵥ d.alpha q = 0 at hx
  rw [hx,add_zero] at g
  rw [h,dotProduct_smul,hx,smul_zero,add_zero] at k
  obtain ⟨t,e⟩ := stay R r dp f (d.in_K f.mem g k)
  have ar : d.alpha r = t • d.alpha q := by
    obtain ⟨_,A,_,fit⟩ := (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans d.big)).mp e
    apply sub_eq_zero.mp
    rw [← map_smul,← map_sub]
    exact d.hx.aff_iff.mp ⟨A,fun i hi => fit i (nbr_subset hi)⟩
  have pr : polar (d.L r) (p v) = t • polar (d.L q) (p v) := by
    have sk := d.trivial_Y e
    rw [map_sub,map_smul,transpose_sub,transpose_smul] at sk
    have eq : d.L r + (d.L r)ᵀ = t • (d.L q + (d.L q)ᵀ) := by
      rw [smul_add,sub_eq_iff_eq_add.mp sk]; abel
    rw [polar,eq,smul_mulVec]; rfl
  have db := f.da
  have dQ : R.mat (d.L q + (d.L q)ᵀ) (d.L r + (d.L r)ᵀ) :=
    fun i j => R.add (f.dy i j) (f.dy j i)
  have dc : R.vec (polar (d.L q) (p v)) (polar (d.L q) x + polar (d.L r) (p v)) :=
    Rule.mv dQ dv
  rw [ar] at db
  rw [pr] at dc
  have l := proportional_diff db dc ⟨a,h⟩ nz x hx
  rw [polar_eval] at l
  unfold quadratic
  linarith

lemma diff_rate {R : Rule} (dp : ∀ i, i ≠ v → R.vec (p i) 0) (f : d.Change R q r)
    (iv : i ≠ v) (jv : j ≠ v) : R.relate (sigma p q i j) (sigma p r i j) := by
  have z := R.add (Rule.dot (dp i iv) (f.rate j jv)) (Rule.dot (dp j jv) (f.rate i iv))
  simpa [sigma] using z

lemma both (h : d.Directions i j q r) : d.Transverse q ∧ d.Transverse r := by
  constructor
  · apply d.transverse h.m h.live
    intro R y dp f k
    have z := diff_quad f.dy (dp u d.s.ne.symm) h.fix
    rw [zero_dotProduct,add_zero] at z
    let t := sigma p y i j / sigma p q i j
    exact ⟨t,h.kill _ (d.K.sub_mem k (d.K.smul_mem t h.m)) (by
      rw [map_sub,map_smul,h.fix,smul_zero,sub_zero]; exact z)
      (by rw [rate_sub,div_mul_cancel₀ _ h.act,sub_self])⟩
  apply d.transverse h.mr h.live'
  intro R y dp f k
  have z := Rule.eqZero (d.diff_rate dp f (mem_erase.mp (d.subS h.hi)).1
    (mem_erase.mp (d.subS h.hj)).1) (tr_rate h.tr h.hi h.hj)
  let t := second p u d.L y / second p u d.L r
  exact ⟨t,h.kill _ (d.K.sub_mem k (d.K.smul_mem t h.mr))
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h.nz,sub_self])
    (by rw [rate_sub,z,tr_rate h.tr h.hi h.hj,mul_zero,sub_zero])⟩

omit d in
lemma resolve (x y : Point 4) (nz : x ≠ 0) (ind : ∀ t : ℝ, y ≠ t • x) (a b : ℝ) :
    ∃ z : Point 4, z ⬝ᵥ x = a ∧ z ⬝ᵥ y = b := by
  let t := y ⬝ᵥ x / (x ⬝ᵥ x)
  let u := y - t • x
  have n : x ⬝ᵥ x ≠ 0 := fun e => nz (Four.dot_self_zero e)
  have h : u ⬝ᵥ x = 0 := by
    rw [show u = _ from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]
  have k : u ⬝ᵥ y ≠ 0 := by
    intro e
    apply ind t
    apply sub_eq_zero.mp
    apply Four.dot_self_zero
    change u ⬝ᵥ (y - t • x) = 0
    rw [dotProduct_sub,dotProduct_smul,e,h,smul_zero,sub_zero]
  let c := a / (x ⬝ᵥ x)
  let z := (b - c * (x ⬝ᵥ y)) / (u ⬝ᵥ y)
  refine ⟨c • x + z • u,?_,?_⟩
  · rw [add_dotProduct,smul_dotProduct,smul_dotProduct,h,smul_zero,add_zero,smul_eq_mul,
      div_mul_cancel₀ _ n]
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ k,
    add_sub_cancel]

lemma modulo {ι : Type} [Finite ι] (t : d.Transverse q) (m : r ∈ W₁) (y : ι → ℝ) :
    ∃ (R : Rule) (s : Config n 4) (z : ι → ℝ), (∀ i, i ≠ v → R.vec (p i) 0) ∧
      (∀ i, R.relate (y i) (z i)) ∧ d.Change R q s ∧ r - s ∈ d.K := by
  obtain ⟨x,h,k⟩ := resolve _ _ t.2.1 t.2.2 (-(p v ⬝ᵥ d.alpha r)) (-(second p v d.L r))
  obtain ⟨R,z,dv,dp,dy,c⟩ := d.move (fun _ : Unit => q) (fun _ => t.1.1) x y
  obtain ⟨s,f⟩ := c ()
  have a := Rule.eqZero (Rule.dot dv f.da) (d.alpha_zero t.1)
  have b := diff_quad f.dy dv (d.quadratic_zero t.1)
  rw [h,← sub_eq_add_neg,sub_eq_zero] at a
  rw [k,← sub_eq_add_neg,sub_eq_zero] at b
  refine ⟨R,s,z,dp,dy,f,d.in_K (Submodule.sub_mem _ m f.mem) ?_ ?_⟩
  · rw [map_sub,dotProduct_sub,a,sub_self]
  rw [map_sub,show second p v d.L s = _ from b,sub_self]

end Six
end Rigidity.E3.Bad
