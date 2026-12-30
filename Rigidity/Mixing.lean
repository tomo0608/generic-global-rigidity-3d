import Rigidity.Circuit
open Filter Topology Module
open scoped Classical
noncomputable section
namespace Rigidity
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem no_mixing {x : E} {f g u : E → F} {a b : E → ℝ}
    {D G H : E →L[ℝ] F} {A B : E →L[ℝ] ℝ}
    (df : HasFDerivAt f D x) (dg : HasFDerivAt g G x) (du : HasFDerivAt u H x)
    (da : HasFDerivAt a A x) (db : HasFDerivAt b B x)
    (plane : ∀ᶠ y in 𝓝 x, u y = a y • f y + b y • g y)
    (nz : u x ≠ 0) (hom : u x ∈ LinearMap.range H.toLinearMap)
    (gap : finrank ℝ (LinearMap.range H.toLinearMap) + 1 <
      finrank ℝ (LinearMap.range (D+G).toLinearMap))
    (split : ∀ v, ∃ l r, D l = D v ∧ G l = 0 ∧ D r = 0 ∧ G r = G v) :
    a x = 0 ∨ b x = 0 := by
  by_contra! ne
  let U := LinearMap.range H.toLinearMap
  let V := Submodule.span ℝ ({f x,g x} : Set F)
  let W := U ⊔ V
  have vf : f x ∈ V := Submodule.subset_span (by simp)
  have vg : g x ∈ V := Submodule.subset_span (by simp)
  have vu : u x ∈ V := by
    rw [plane.self_of_nhds]
    exact V.add_mem (V.smul_mem _ vf) (V.smul_mem _ vg)
  have common : 1 ≤ finrank ℝ ↥(U ⊓ V) :=
    Submodule.one_le_finrank_iff.mpr ((U ⊓ V : Submodule ℝ F).ne_bot_iff.mpr ⟨u x,⟨hom,vu⟩,nz⟩)
  have small : finrank ℝ V ≤ 2 := by
    apply (finrank_span_le_card (R := ℝ) {f x,g x}).trans
    simp only [Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have z := du.unique (((da.smul df).add (db.smul dg)).congr_of_eventuallyEq plane)
  have both (v) : a x • D v + b x • G v ∈ W := by
    have d : H v = a x • D v + A v • f x + (b x • G v + B v • g x) := by
      rw [z]; rfl
    have e : a x • D v + b x • G v = H v - (A v • f x + B v • g x) := by rw [d]; abel
    rw [e]
    have mem : H v ∈ U := ⟨v,rfl⟩
    exact W.sub_mem ((show U ≤ W from le_sup_left) mem)
      ((show V ≤ W from le_sup_right) (V.add_mem (V.smul_mem _ vf) (V.smul_mem _ vg)))
  have le : LinearMap.range (D+G).toLinearMap ≤ W := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨l,r,h1,h2,h3,h4⟩ := split v
    have left := both l
    have right := both r
    rw [h1,h2,smul_zero,add_zero] at left
    rw [h3,h4,smul_zero,zero_add] at right
    exact W.add_mem ((W.smul_mem_iff ne.1).mp left) ((W.smul_mem_iff ne.2).mp right)
  have bound := Submodule.finrank_mono le
  have dim := U.finrank_sup_add_finrank_inf_eq V
  change finrank ℝ U + 1 < _ at gap
  unfold W at bound
  omega

theorem unmixed_pair {x : E} {f g u v : E → F} {a b : E → ℝ}
    {D G H J : E →L[ℝ] F} {A B : E →L[ℝ] ℝ}
    (df : HasFDerivAt f D x) (dg : HasFDerivAt g G x)
    (du : HasFDerivAt u H x) (dv : HasFDerivAt v J x)
    (da : HasFDerivAt a A x) (db : HasFDerivAt b B x)
    (plane : ∀ᶠ y in 𝓝 x, u y = a y • f y + b y • g y)
    (sum : ∀ᶠ y in 𝓝 x, u y + v y = f y + g y)
    (nu : u x ≠ 0) (nv : v x ≠ 0)
    (hu : u x ∈ LinearMap.range H.toLinearMap) (hv : v x ∈ LinearMap.range J.toLinearMap)
    (gu : finrank ℝ (LinearMap.range H.toLinearMap) + 1 <
      finrank ℝ (LinearMap.range (D+G).toLinearMap))
    (gv : finrank ℝ (LinearMap.range J.toLinearMap) + 1 <
      finrank ℝ (LinearMap.range (D+G).toLinearMap))
    (split : ∀ z, ∃ l r, D l = D z ∧ G l = 0 ∧ D r = 0 ∧ G r = G z) :
    (u x = f x ∧ v x = g x) ∨ (u x = g x ∧ v x = f x) := by
  have q : ∀ᶠ y in 𝓝 x, v y = (1-a y) • f y + (1-b y) • g y := by
    filter_upwards [plane,sum] with y p s
    rw [sub_smul,sub_smul,one_smul,one_smul,eq_sub_of_add_eq' s,p]
    abel
  have h := no_mixing df dg du da db plane nu hu gu split
  have k := no_mixing df dg dv ((hasFDerivAt_const (1:ℝ) x).sub da)
    ((hasFDerivAt_const (1:ℝ) x).sub db) q nv hv gv split
  change 1-a x = 0 ∨ 1-b x = 0 at k
  rw [sub_eq_zero,sub_eq_zero] at k
  rw [plane.self_of_nhds,q.self_of_nhds]
  rcases h with e|e <;> rcases k with t|t <;> first | (exfalso; linarith) | simp [e,← t]
end Rigidity
