module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadSixKernel

@[expose] public section

/-! Directional derivatives in the deleted neighbour's position. The
single test defining W uses the other (fixed) deleted label. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d

omit d in
structure Change (d : Six G V S p u v a ℓ M) (R : Rule) (q r : Config n 4) : Prop where
  mem : r ∈ W₁
  rate : ∀ i, i ≠ v → R.vec (q i) (r i)
  da : R.vec (d.alpha q) (d.alpha r)
  db : ∀ w ∈ B₁, R.vec (d.beta w q) (d.beta w r)
  dx : R.mat (d.X q) (d.X r)
  dy : R.mat (d.L q) (d.L r)

lemma move {ι κ : Type} [Finite ι] [Finite κ] (Q : ι → Config n 4)
    (m : ∀ i, Q i ∈ W₁) (x : Point 4) (y : κ → ℝ) :
    ∃ (R : Rule) (z : κ → ℝ), R.vec (p v) x ∧ (∀ i, i ≠ v → R.vec (p i) 0) ∧
      (∀ i, R.relate (y i) (z i)) ∧ ∀ i, ∃ r, d.Change R (Q i) r := by
  let A (i : ι) (j : Fin 3) := if j = 0 then M (Q i) else if j = 1 then d.X (Q i) else d.L (Q i)
  let Z : κ ⊕ (ι × ((Fin n × Fin 4) ⊕ (Fin 3 × Fin 4 × Fin 4))) → ℝ :=
    Sum.elim y (fun e => Sum.elim (flat (Q e.1)) (fun b => A e.1 b.1 b.2.1 b.2.2) e.2)
  let w := fun i : Fin n × Fin 4 => if i.1 = v then x i.2 else 0
  obtain ⟨R,u',h⟩ := Rule.direction d.k.hp w Z
  choose t ht using h
  have dp (i) (ne : i ≠ v) : R.vec (p i) 0 := fun k => by simpa [w,flat,ne] using u' (i,k)
  refine ⟨R,fun i => t (.inl i),fun k => by simpa [w,flat] using u' (v,k),dp,
    fun i => ht (.inl i),fun i => ?_⟩
  let dq : Config n 4 := fun j k => t (.inr (i,.inl (j,k)))
  let dA : Fin 3 → Mat4 := fun j => .of fun k l => t (.inr (i,.inr (j,k,l)))
  let r := Function.update dq v 0
  have da (j) : R.mat (A i j) (dA j) := fun k l => ht (.inr (i,.inr (j,k,l)))
  have dq' (j) : R.vec (Q i j) (dq j) := fun k => ht (.inr (i,.inl (j,k)))
  have f (j) (ne : j ≠ v) : R.vec (Q i j) (r j) := by simpa [r,ne] using dq' j
  have k := d.k.toAnchor.derivative d.out dp f (show R.mat (M (Q i)) (dA 0) from da 0)
  have x' := d.hx.derivative (fun hv => notMem_erase _ _ (nbr_subset hv)) dp f
    (show R.mat (d.X (Q i)) (dA 1) from da 1)
  have eq : d.L r = dA 2 := fits_eq d.k.hp d.s.four.ge (d.s.fit r)
    (derivative_fits (d.s.fit _) (notMem_erase _ _) dp dq' (da 2))
  have dl : R.mat (d.L (Q i)) (d.L r) := by rw [eq]; exact da 2
  have cut := Rule.eqZero (Rule.dot (dp ℓ (fun e => d.out (e ▸ d.k.label))) k.2) (m i).2
  rw [zero_dotProduct,add_zero] at cut
  refine ⟨r,⟨derivative_delete (G := G) (V := V.erase u) (m i).1 dp dq',cut⟩,f,x'.2,
    ?_,by rw [x'.1]; exact da 1,dl⟩
  intro b hb
  have bv := (mem_erase.mp (nbr_subset hb)).1
  have g : R.mat (d.L (Q i))ᵀ (d.L r)ᵀ := fun j k => dl k j
  have s := Rule.mv g (dp b bv)
  rw [mulVec_zero,zero_add] at s
  exact fun j => R.add (f b bv j) (s j)

omit d in
def line (F : Config n 4 →ₗ[ℝ] Point 4) (x : Point 4) : Config n 4 →ₗ[ℝ] ℝ where
  toFun q := x ⬝ᵥ F q
  map_add' q r := by rw [map_add,dotProduct_add]
  map_smul' t q := by rw [map_smul,dotProduct_smul]; rfl

def F (w : Fin n) (x : Point 4) := (line d.alpha x).prod (line (d.beta w) x)

lemma zero_F (hw : w ∈ B₁) (m : q ∈ d.K) : d.F w (p v) q = 0 :=
  Prod.ext (d.alpha_zero m) (d.beta_zero m hw)

lemma full_ker (hw : w ∈ B₁) (full : (W₁).map (d.F w (p v)) = ⊤) :
    W₁ ⊓ LinearMap.ker (d.F w (p v)) = d.K := by
  have sub : d.K ≤ W₁ ⊓ LinearMap.ker (d.F w (p v)) := fun _ m => ⟨m.1,d.zero_F hw m⟩
  have h := map_null W₁ (d.F w (p v))
  rw [full,finrank_top,finrank_prod,finrank_self] at h
  have t := d.dimK
  have x := d.dimW
  exact (Submodule.eq_of_le_of_finrank_eq sub (by omega)).symm

end Six
end Rigidity.E3.Bad
