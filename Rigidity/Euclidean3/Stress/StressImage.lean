module

public import Rigidity.Euclidean3.Geometry.EdgeForm

@[expose] public section

/-! The edge measurements of the entire stress kernel lie in the
restricted tangent image. This is the linearity assertion needed by
the degree argument, proved using compatible derivations. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n}

def kernelSpace (M : StressMatrix n) : Submodule ℝ (Config n 3) where
  carrier := {u | ∀ k, M *ᵥ (fun i => u i k) = 0}
  zero_mem' := fun _ => M.mulVec_zero
  add_mem' := by
    intro u v a b k
    change M *ᵥ ((fun i => u i k) + (fun i => v i k)) = 0
    rw [mulVec_add,a,b,add_zero]
  smul_mem' := by
    intro t u a k
    change M *ᵥ (t • (fun i => u i k)) = 0
    rw [mulVec_smul,a,smul_zero]

def tangent (G : Graph n) (V : Finset (Fin n)) (p : Config n 3) (M : StressMatrix n) :=
  LinearMap.range ((rowMap (restrict G V) 2 p).comp (kernelSpace M).subtype)

lemma tangential_one (G : Graph n) (V : Finset (Fin n)) (p : Config n 3)
    {x : Fin n → ℝ} (z : M *ᵥ x = 0) (k : Fin 3) :
    product G V x (fun i => p i k) ∈ tangent G V p M := by
  let u : Config n 3 := fun i => Pi.single k (x i)
  have a : u ∈ kernelSpace M := by
    intro l
    by_cases e : l = k
    · subst l; simpa [u] using z
    simp [u,Pi.single_apply,e]
    exact M.mulVec_zero
  refine ⟨⟨u,a⟩,funext fun e => ?_⟩
  change rowMap _ 2 p u e = _
  rw [eval_row]
  change (p (src e) - p (dst e)) ⬝ᵥ (u (src e) - u (dst e)) = _
  simp [product,u,dotProduct_sub,dotProduct_single]
  ring

lemma Parameterized.annihilator (g : Parameterized G V p M) (L : Data G V →ₗ[ℝ] ℝ)
    (zero : ∀ r ∈ tangent G V p M, L r = 0) {x y : Fin n → ℝ}
    (hx : M *ᵥ x = 0) (hy : M *ᵥ y = 0) : L (product G V x y) = 0 := by
  have lift (k : Fin 3) : ∃ w, M *ᵥ w = edgeForm L *ᵥ (fun i => p i k) := by
    apply symmetric_range g.2.1.symm
    intro z hz
    rw [edgeForm_eval]
    exact zero _ (tangential_one G V p hz k)
  choose w hw using lift
  let v : Config n 3 := fun i k => -w k i
  have compat (k) : M *ᵥ (fun i => v i k) + edgeForm L *ᵥ (fun i => p i k) = 0 := by
    change M *ᵥ (-w k) + _ = 0
    rw [mulVec_neg,hw,neg_add_cancel]
  obtain ⟨R,_,m,u⟩ := g.vary (edgeForm_stress L) compat y
  choose dy hdy using u
  have t := rule_product m hdy hy
  rw [← edgeForm_eval,eq_neg_of_add_eq_zero_right t,dotProduct_neg,dotProduct_mulVec,
    ← mulVec_transpose,g.2.1.symm.eq,hx,zero_dotProduct,neg_zero]

lemma Parameterized.product_mem (g : Parameterized G V p M) {x y : Fin n → ℝ}
    (hx : M *ᵥ x = 0) (hy : M *ᵥ y = 0) : product G V x y ∈ tangent G V p M := by
  by_contra out
  obtain ⟨L,h,zero⟩ := Star.separator out
  exact zero_ne_one ((g.annihilator L zero hx hy).symm.trans h)

theorem Parameterized.linear_image (g : Parameterized G V p M) (hq : q ∈ kernelSpace M) :
    measurements (restrict G V) 2 q ∈ tangent G V p M := by
  have h : measurements (restrict G V) 2 q =
      ∑ k, product G V (fun i => q i k) (fun i => q i k) := by
    funext e
    simp [measurements,measure_sq,product,Finset.sum_apply,pow_two,src,dst]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => g.product_mem (hq k) (hq k)

end Rigidity.E3.GHT
