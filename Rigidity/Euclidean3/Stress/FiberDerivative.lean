module

public import Rigidity.Euclidean3.Stress.RegularFiber
public import Rigidity.Euclidean3.Geometry.Rotations

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


def df (A : Slots G V) (M : StressMatrix n) (o : Fin n) (x : Config n 3) :
    pinnedSpace M V o →L[ℝ] (A → ℝ) :=
  (pick A).toContinuousLinearMap.comp
    ((derivAll (restrict G V) 2 x).comp (pinnedSpace M V o).subtypeL)

lemma strict (A : Slots G V) (x : pinnedSpace M V o) :
    HasStrictFDerivAt (fun y : pinnedSpace M V o => measure A y.val) (df A M o x.val) x := by
  exact (pick A).toContinuousLinearMap.hasStrictFDerivAt.comp x
    ((all_strict (G := restrict G V) (x := x.val) (by norm_num : (1 : ℝ) < 2)).comp x
      (pinnedSpace M V o).subtypeL.hasStrictFDerivAt)

lemma df_apply (A : Slots G V) (x : Config n 3) (u : pinnedSpace M V o) :
    df A M o x u = (2 : ℝ) • projected A M o x u := by
  have d : derivAll (restrict G V) 2 x u.val = (2 : ℝ) • rowMap (restrict G V) 2 x u.val :=
    funext fun i => deriv_apply _ i
  change pick A (derivAll (restrict G V) 2 x u.val) = _
  rw [d,map_smul]
  rfl

lemma df_surj (sur : Function.Surjective (projected A M o q)) :
    Function.Surjective (df A M o q) := by
  intro y
  obtain ⟨x,e⟩ := sur ((2 : ℝ)⁻¹ • y)
  exact ⟨x,by rw [df_apply,e,smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩

lemma gauge_surj (h : q ∈ pinnedSpace M V o) (L : Config n 3 →ₗ[ℝ] Point 3)
    (cut : ∀ Q : Mat, Qᵀ = -Q → L (fun i => Q *ᵥ q i) = 0 → Q = 0)
    (sur : Function.Surjective (projected A M o q)) :
    Function.Surjective ((df A M o q).prod
      (L.toContinuousLinearMap.comp (pinnedSpace M V o).subtypeL)) := by
  have inj : Function.Injective (L.comp (act q)) := by
    intro u v e
    apply sub_eq_zero.mp
    apply spin_zero
    apply cut _ (spin_skew _)
    change L.comp (act q) (u-v) = 0
    rw [map_sub,e,sub_self]
  rintro ⟨a,b⟩
  obtain ⟨y,ey⟩ := df_surj sur a
  obtain ⟨u,eu⟩ := (LinearMap.injective_iff_surjective.mp inj) (b - L y.val)
  let z := orbitVel G h u
  have zero : df A M o q z.val = 0 := by
    rw [df_apply,projected,LinearMap.comp_apply,LinearMap.mem_ker.mp z.property,map_zero,smul_zero]
  refine ⟨z.val+y,Prod.ext ?_ ?_⟩
  · change df A M o q (z.val+y) = a
    rw [map_add,zero,zero_add,ey]
  change L (act q u + y.val) = b
  rw [map_add,← LinearMap.comp_apply,eu,sub_add_cancel]

end Rigidity.E3.GHT
