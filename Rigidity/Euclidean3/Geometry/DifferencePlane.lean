module

public import Rigidity.Euclidean3.Geometry.Vary

@[expose] public section

/-! A non-affine star forces a genuine plane of solutions. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Star
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3} {v : Fin n}

lemma diff_match (w : Witness G V v p q) (hv : v ∈ V)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p) (x y : Point 3) :
    (∀ i ∈ nbr G V v, ∀ j ∈ nbr G V v,
      sq x (p i) - sq x (p j) = sq y (q i) - sq y (q j)) ↔
    radial (nbr G V v) v p (x-p v) = radial (nbr G V v) v q (y-q v) := by
  let W := nbr G V v
  let a := radial W v p (x-p v)
  let b := radial W v q (y-q v)
  have d (i : W) : sq (p i) (p v) = sq (q i) (q v) :=
    w.2.1 _ _ ⟨(mem_filter.mp i.property).1,hv,(mem_filter.mp i.property).2.symm⟩
  have formula (i : W) : sq x (p i) - sq y (q i) =
      sq x (p v) - sq y (q v) - 2 * (a i - b i) := by
    rw [gram_sq _ _ (p v),gram_sq y _ (q v),d,dotProduct_comm (x-p v),dotProduct_comm (y-q v)]
    change _ = _ - 2 * ((p i - p v) ⬝ᵥ (x-p v) - (q i - q v) ⬝ᵥ (y-q v))
    ring
  constructor
  · intro m
    obtain ⟨j,_,_⟩ := nonzero w
    have f : a - b = (a j - b j) • (1 : W → ℝ) := by
      funext i
      change a i - b i = (a j - b j) * 1
      linarith only [formula i,formula j,m i i.property j j.property]
    have z : a j - b j = 0 := by
      by_contra ne
      have h : a - b ∈ space G V v p := Submodule.sub_mem _
        (contains w.1 (q := p) (fun _ _ _ => rfl) hv (LinearMap.mem_range_self _ _))
        (contains w.1 w.2.1 hv (LinearMap.mem_range_self _ _))
      rw [f] at h
      exact out (by simpa [smul_smul,ne] using Submodule.smul_mem _ (a j - b j)⁻¹ h)
    rw [z,zero_smul] at f
    exact sub_eq_zero.mp f
  intro e i hi j hj
  change a = b at e
  have u := formula ⟨i,hi⟩
  have r := formula ⟨j,hj⟩
  rw [e] at u r
  dsimp only at u r
  linarith

lemma linear_dot (L : Point 3 →ₗ[ℝ] ℝ) :
    ∃ u : Point 3, ∀ x, L x = x ⬝ᵥ u := by
  refine ⟨fun i => L (Pi.single i 1),fun x => ?_⟩
  have k : ∑ i : Fin 3, x i • (Pi.single i 1 : Point 3) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = L (∑ i : Fin 3, x i • (Pi.single i 1 : Point 3)) := by rw [k]
    _ = _ := by simp [map_sum,dotProduct]

theorem plane (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p) :
    DifferencePlane (nbr G V v) p q := by
  let W := nbr G V v
  let P := radial W v p
  let Q := radial W v q
  have dp : Module.finrank ℝ (LinearMap.range P) = 3 := dim s.1 w.1 (fun _ _ _ => rfl)
  have dq : Module.finrank ℝ (LinearMap.range Q) = 3 := dim s.1 w.1 w.2.1
  have ps : LinearMap.range P ≤ space G V v p := contains w.1 (fun _ _ _ => rfl) s.1.1
  have qs : LinearMap.range Q ≤ space G V v p := contains w.1 w.2.1 s.1.1
  have bad : ¬ LinearMap.range P ≤ LinearMap.range Q := by
    intro sub
    have eq := Submodule.eq_of_le_of_finrank_eq sub (dp.trans dq.symm)
    obtain ⟨b,m⟩ := nonradial s w out
    apply m
    rw [delta_formula w s.1.1]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (LinearMap.mem_range_self _ _) ?_)
    change Q _ ∈ LinearMap.range P
    rw [eq]
    exact LinearMap.mem_range_self _ _
  obtain ⟨y,py,ny⟩ := Set.not_subset.mp (show ¬ (LinearMap.range P : Set (W → ℝ)) ⊆
    (LinearMap.range Q : Set (W → ℝ)) from bad)
  obtain ⟨L,ly,z⟩ := separator (show y ∉ LinearMap.range Q from ny)
  have small' := small s w.1
  have gen := codim_one _ _ qs (by rw [dq]; exact small') (ps py) ny
  obtain ⟨u,h⟩ := linear_dot (L.comp P)
  change ∀ x, L (P x) = x ⬝ᵥ u at h
  have nz : u ≠ 0 := by
    obtain ⟨t,rfl⟩ := (show y ∈ LinearMap.range P from py)
    intro eq
    rw [h,eq,dotProduct_zero] at ly
    exact zero_ne_one ly
  refine ⟨u,p v ⬝ᵥ u,nz,fun x => ?_⟩
  have m : L (P (x-p v)) = x ⬝ᵥ u - p v ⬝ᵥ u := by rw [h,sub_dotProduct]
  constructor
  · intro e
    obtain ⟨t,a⟩ := gen _ (ps (LinearMap.mem_range_self _ (x-p v)))
    have c := z _ a
    rw [map_sub,map_smul,m,e,ly,smul_eq_mul] at c
    rw [show t = 0 by linarith only [c],zero_smul,sub_zero] at a
    obtain ⟨b,eq⟩ := a
    refine ⟨b + q v,(diff_match w s.1.1 out _ _).mpr ?_⟩
    rw [add_sub_cancel_right]
    exact eq.symm
  rintro ⟨b,a⟩
  have k : P (x-p v) ∈ LinearMap.range Q := ⟨b-q v,((diff_match w s.1.1 out x b).mp a).symm⟩
  exact sub_eq_zero.mp (m.symm.trans (z _ k))

end Rigidity.E3.Star
