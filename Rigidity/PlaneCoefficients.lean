import Rigidity.PlaneSpan
open Filter Topology Module
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
  {x : E} {f g u v : E → I → ℝ}

def minor (i j : I) (f g : E → I → ℝ) (y : E) :=
  f y i * g y j - g y i * f y j

lemma diff_minor (i j : I) (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (minor i j f g) x := by
  have a := differentiableAt_pi.mp df
  have b := differentiableAt_pi.mp dg
  exact ((a i).mul (b j)).sub ((b i).mul (a j))

theorem coefficients (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (du : DifferentiableAt ℝ u x) (i j : I) (hne : minor i j f g x ≠ 0)
    (plane : ∀ᶠ y in 𝓝 x, ∃ a b : ℝ, u y = a • f y + b • g y) :
    ∃ a b : E → ℝ, DifferentiableAt ℝ a x ∧ DifferentiableAt ℝ b x ∧
      ∀ᶠ y in 𝓝 x, u y = a y • f y + b y • g y := by
  have d := diff_minor i j df dg
  refine ⟨minor i j u g / minor i j f g,minor i j f u / minor i j f g,?_,?_,?_⟩
  · simp only [div_eq_mul_inv]; exact (diff_minor i j du dg).mul (d.inv hne)
  · simp only [div_eq_mul_inv]; exact (diff_minor i j df du).mul (d.inv hne)
  filter_upwards [plane,d.continuousAt.eventually_ne hne] with y hy ny
  obtain ⟨a,b,h⟩ := hy
  have ha : minor i j u g y / minor i j f g y = a := by
    apply (div_eq_iff ny).mpr
    simp only [minor,h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hb : minor i j f u y / minor i j f g y = b := by
    apply (div_eq_iff ny).mpr
    simp only [minor,h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simpa only [Pi.div_apply,ha,hb] using h

theorem unmixed_of_span {D G H J : E →L[ℝ] (I → ℝ)}
    (df : HasFDerivAt f D x) (dg : HasFDerivAt g G x)
    (du : HasFDerivAt u H x) (dv : HasFDerivAt v J x)
    (i j : I) (hne : minor i j f g x ≠ 0)
    (plane : ∀ᶠ y in 𝓝 x, ∃ a b : ℝ, u y = a • f y + b • g y)
    (sum : ∀ᶠ y in 𝓝 x, u y + v y = f y + g y)
    (nu : u x ≠ 0) (nv : v x ≠ 0)
    (hu : u x ∈ LinearMap.range H.toLinearMap) (hv : v x ∈ LinearMap.range J.toLinearMap)
    (gu : finrank ℝ (LinearMap.range H.toLinearMap) + 1 <
      finrank ℝ (LinearMap.range (D+G).toLinearMap))
    (gv : finrank ℝ (LinearMap.range J.toLinearMap) + 1 <
      finrank ℝ (LinearMap.range (D+G).toLinearMap))
    (split : ∀ z, ∃ l r, D l = D z ∧ G l = 0 ∧ D r = 0 ∧ G r = G z) :
    (u x = f x ∧ v x = g x) ∨ (u x = g x ∧ v x = f x) := by
  obtain ⟨a,b,da,db,eq⟩ := coefficients df.differentiableAt dg.differentiableAt
    du.differentiableAt i j hne plane
  exact unmixed_pair df dg du dv da.hasFDerivAt db.hasFDerivAt eq sum nu nv hu hv gu gv split
end Rigidity.Plane
