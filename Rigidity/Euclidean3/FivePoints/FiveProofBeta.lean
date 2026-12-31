module

public import Rigidity.Euclidean3.FivePoints.FiveProofDrops

@[expose] public section

/-! The proportionality lemma for a neighbour of degree six. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p u a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d


lemma scalar (jt : Source.jt44) (hw : w ∈ B₁) :
    ∃ t : ℝ, ∀ q ∈ W₁, p v ⬝ᵥ d.beta w q = t * (p v ⬝ᵥ d.alpha q) := by
  obtain ⟨q,m,nz⟩ := d.alpha_live jt
  let A := line d.alpha (p v)
  let B := line (d.beta w) (p v)
  have n : A q ≠ 0 := nz
  refine ⟨B q / A q,?_⟩
  intro r h
  change B r = B q / A q * A r
  by_contra e
  let z := r - (A r / A q) • q
  have mz : z ∈ W₁ := Submodule.sub_mem _ h (Submodule.smul_mem _ _ m)
  have za : A z = 0 := by
    rw [show z = _ from rfl,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]
  have zb : B z ≠ 0 := by
    rw [show z = _ from rfl,map_sub,map_smul,smul_eq_mul,sub_ne_zero]
    convert e using 1
    ring
  have full : (W₁).map (d.F w (p v)) = ⊤ := by
    apply top_unique
    rintro ⟨i,j⟩ _
    let l := i / A q
    let t := (j - l * B q) / B z
    refine ⟨l • q + t • z,Submodule.add_mem _ (Submodule.smul_mem _ _ m)
      (Submodule.smul_mem _ _ mz),Prod.ext ?_ ?_⟩
    · change A (l • q + t • z) = i
      rw [map_add,map_smul,map_smul,za,smul_zero,add_zero,smul_eq_mul,div_mul_cancel₀ _ n]
    change B (l • q + t • z) = j
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ zb,add_sub_cancel]
  obtain ⟨f⟩ := d.frame jt hw full
  exact f.impossible

lemma diff_scalar {R : Rule} {x : Point 4} {t dt : ℝ} (hw : w ∈ B₁)
    (k : ∀ q ∈ W₁, p v ⬝ᵥ d.beta w q = t * (p v ⬝ᵥ d.alpha q))
    (m : q ∈ W₁) (c : d.Change R q r) (dv : R.vec (p v) x) (e : R.relate t dt) :
    x ⬝ᵥ (d.beta w q - t • d.alpha q) = dt * (p v ⬝ᵥ d.alpha q) := by
  have a := Rule.dot dv (c.db w hw)
  rw [k _ m] at a
  have z := R.unique a (R.mul e (Rule.dot dv c.da))
  rw [k _ c.mem] at z
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linear_combination z

lemma beta_on_kernel {t : ℝ} (hw : w ∈ B₁)
    (k : ∀ q ∈ W₁, p v ⬝ᵥ d.beta w q = t * (p v ⬝ᵥ d.alpha q))
    (m : q ∈ W₁) (z : p v ⬝ᵥ d.alpha q = 0) : d.beta w q = t • d.alpha q := by
  let x := d.beta w q - t • d.alpha q
  obtain ⟨R,y,dv,_,dt,c⟩ := d.move (fun _ : Unit => q) (fun _ => m) x (fun _ : Unit => t)
  obtain ⟨r,h⟩ := c ()
  have a := d.diff_scalar hw k m h dv (dt ())
  rw [z,mul_zero] at a
  exact sub_eq_zero.mp (Four.dot_self_zero a)

lemma alpha_kernel (jt : Source.jt44) (m : q ∈ d.K) (z : d.alpha q = 0) : q ∈ C₁ := by
  apply d.beta_kernel jt m
  intro w hw
  obtain ⟨t,k⟩ := d.scalar jt hw
  rw [d.beta_on_kernel hw k m.1 (d.alpha_zero m),z,smul_zero]

lemma proportional (jt : Source.jt44) (hw : w ∈ B₁) :
    ∃ t : ℝ, ∀ q ∈ W₁, d.beta w q = t • d.alpha q := by
  obtain ⟨t,k⟩ := d.scalar jt hw
  refine ⟨t,?_⟩
  intro r mr
  by_contra ne
  let x := d.beta w r - t • d.alpha r
  have nz : x ⬝ᵥ x ≠ 0 := fun e => ne (sub_eq_zero.mp (Four.dot_self_zero e))
  let H := line d.alpha x
  have small : d.K ⊓ LinearMap.ker H ≤ C₁ := by
    intro q m
    let Q (i : Bool) := if i then r else q
    have mem (i) : Q i ∈ W₁ := by cases i; exact m.1.1; exact mr
    obtain ⟨R,y,dv,_,dt,c⟩ := d.move Q mem x (fun _ : Unit => t)
    obtain ⟨r',e⟩ := c true
    obtain ⟨q',g⟩ := c false
    change d.Change R q q' at g
    have a := d.diff_scalar hw k mr e dv (dt ())
    have n : y () ≠ 0 := by
      intro z
      rw [z,zero_mul] at a
      exact nz a
    have z := Rule.eqZero (Rule.dot dv g.da) (d.alpha_zero m.1)
    rw [show x ⬝ᵥ d.alpha q = 0 from m.2,add_zero] at z
    have u := d.beta_on_kernel hw k m.1.1 (d.alpha_zero m.1)
    have l := d.beta_on_kernel hw k g.mem z
    apply d.alpha_kernel jt m.1
    funext i
    have b := g.db w hw i
    rw [u,l,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at b
    have h := R.unique b (R.mul (dt ()) (g.da i))
    exact (mul_eq_zero.mp (show y () * d.alpha q i = 0 by linarith)).resolve_left n
  have h := map_null d.K H
  have l := Submodule.finrank_mono small
  have a := d.dimK jt
  have b : finrank ℝ (d.K.map H) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  omega

theorem propbeta (jt : Source.jt44) :
    ∃ t : Fin n → ℝ, (∀ w ∈ B₁, ∀ q ∈ W₁, d.beta w q = t w • d.alpha q) ∧
      2 ≤ ((B₁).filter fun w => t w ≠ 0).card := by
  choose! t k using fun w hw => d.proportional jt (w := w) hw
  refine ⟨t,k,(d.beta_pair jt).trans (card_le_card ?_)⟩
  intro w hw
  obtain ⟨h,q,m,ne⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨h,fun z => ne ?_⟩
  rw [k w h q m.1,z,zero_smul]

end Six
end Rigidity.E3.FiveProof
