module

public import Rigidity.Euclidean3.Mirror.MirrorDerivation

@[expose] public section

/-! The distance-difference plane forces the nonconstant branch.
We first show that an arbitrary equivalent realization has a
three-dimensional affine span on the neighbours. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
open Star
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {v : Fin n}
  {p q : Config n 3}

lemma tangent (hp : AlgebraicGeneric p) (eq : Equivalent (restrict G V) 2 p q)
    (u : Config n 3) :
    ∃ D : Diff, FixedAt G V q (u - fun i => diff D (q i)) := by
  obtain ⟨w,hw⟩ := (show rowMap (restrict G V) 2 q u ∈ LinearMap.range
    (rowMap (restrict G V) 2 p) by rw [differential_image hp eq]; exact ⟨_,rfl⟩)
  obtain ⟨D,hD⟩ := prescribe hp w
  refine ⟨D,mem_row_ker.mp ?_⟩
  rw [LinearMap.mem_ker,map_sub,← hw,sub_eq_zero]
  funext e
  have z := congrArg D (show sq (p e.val.1) (p e.val.2) = sq (q e.val.1) (q e.val.2)
    from eq _ _ e.property.2)
  rw [diff_sq,diff_sq,hD,hD] at z
  rw [eval_row,eval_row]
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) z

lemma radial_rigid (s : Step G V v) (w : Witness G V v p q)
    (u : Config n 3) (m : FixedAt G V q u) (z : Point 3) :
    (fun i : nbr G V v => (u i - u v) ⬝ᵥ z) ∈ LinearMap.range (radial (nbr G V v) v q) := by
  let W := nbr G V v
  let f : (W → ℝ) →ₗ[ℝ] Point 3 := {
    toFun := fun a => ∑ i : W, a i • (q i - q v)
    map_add' := by intros; simp [add_smul,sum_add_distrib]
    map_smul' := by intros; simp [smul_sum,smul_smul] }
  have onto : Function.Surjective f := by
    intro x
    by_contra out
    obtain ⟨L,one,zero⟩ := Star.separator (show x ∉ LinearMap.range f from out)
    obtain ⟨b,e⟩ := Star.linear_dot L
    have bz : b = 0 := by
      apply radial_span w.1 w.2.1 s.2.2.1.1 s.2.1.1 s.1
      intro j hj
      have a := zero _ (LinearMap.mem_range_self f (Pi.single (⟨j,hj⟩ : W) 1))
      simpa [e,f,Pi.single_apply,ite_smul] using a
    rw [e,bz,dotProduct_zero] at one
    exact zero_ne_one one
  obtain ⟨c,hc⟩ := onto z
  have fix {i j} (hi : i ∈ V) (hj : j ∈ V) := s.2.2.1.1.fixed s.2.1.1 (Subset.refl _) (by have := s.2.1.1; omega)
    w.1 w.2.1 m hi hj
  refine ⟨-∑ j : W, c j • (u j - u v),funext fun i => ?_⟩
  change (q i - q v) ⬝ᵥ (-∑ j : W, c j • (u j - u v)) = _
  rw [← hc]
  change _ = (u i - u v) ⬝ᵥ (∑ j : W, c j • (q j - q v))
  have dotProduct_sum (x : Point 3) (g : W → Point 3) :
      x ⬝ᵥ (∑ i, g i) = ∑ i, x ⬝ᵥ g i := by
    simp only [dotProduct,Finset.sum_apply,mul_sum]
    exact sum_comm
  rw [dotProduct_neg,dotProduct_sum,dotProduct_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_neg]
  congr 1
  have hi := (mem_filter.mp i.property).1
  have hj := (mem_filter.mp j.property).1
  have ij := fix hi hj
  have iv := fix hi s.1
  have jv := fix hj s.1
  rw [dotProduct_comm (u i - u v)]
  simp only [vel,sub_dotProduct,dotProduct_sub] at ij iv jv ⊢
  linarith

lemma no_constant_q (s : Step G V v) (w : Witness G V v p q) :
    (1 : nbr G V v → ℝ) ∉ LinearMap.range (radial (nbr G V v) v q) := by
  let W := nbr G V v
  rintro ⟨z,e⟩
  have nz : z ≠ 0 := by
    intro eq
    obtain ⟨i,_,_⟩ := Star.nonzero w
    rw [eq,map_zero] at e
    exact zero_ne_one (congrFun e i)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
  change z k ≠ 0 at hk
  have top : LinearMap.range (radial W v q) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let u : Config n 3 := fun i => if hi : i ∈ W then
      (x ⟨i,hi⟩ / z k) • (Pi.single k 1 : Point 3) else 0
    obtain ⟨D,hD⟩ := tangent w.1 w.2.1 u
    have a := radial_rigid s w _ hD z
    have b := Submodule.sub_mem _ a (LinearMap.mem_range_self (radial W v q) (diff D z))
    convert b using 1
    funext i
    have ev : (q i - q v) ⬝ᵥ z = 1 := congrFun e i
    have z' := congrArg D ev
    rw [diff_dot,diff_sub,Derivation.map_one_eq_zero,dotProduct_comm z] at z'
    have vm : v ∉ W := fun h => (mem_erase.mp (nbr_subset h)).1 rfl
    have x' : u i ⬝ᵥ z = x i := by
      simp [u,i.property,smul_dotProduct,div_mul_cancel₀ _ hk]
    change x i = (u i - diff D (q i) - (u v - diff D (q v))) ⬝ᵥ z -
      (q i-q v) ⬝ᵥ diff D z
    rw [show u v = 0 by simp [u,vm]]
    simp only [sub_dotProduct,x',zero_dotProduct] at z' ⊢
    linarith
  have eq := Star.dim s w.1 w.2.1
  rw [top,finrank_top,Module.finrank_pi,Fintype.card_coe] at eq
  have := s.2.1.degree s.1
  omega

theorem outside (s : OneStep G V v) (w : Witness G V v p q)
    (pl : DifferencePlane (nbr G V v) p q) :
    (1 : nbr G V v → ℝ) ∉ space G V v p := by
  intro mem
  obtain ⟨u,c,nz,eq⟩ := pl
  let W := nbr G V v
  have all (x : Point 3) : x ⬝ᵥ u = c := by
    apply (eq x).mpr
    have gen := codim_one _ _ (contains w.1 w.2.1 s.1.1)
      (by rw [Star.dim s.1 w.1 w.2.1]; exact small s w.1) mem (no_constant_q s.1 w)
    obtain ⟨t,z,h⟩ := gen _ (contains w.1 (q := p) (fun _ _ _ => rfl) s.1.1
      (LinearMap.mem_range_self _ (x-p v)))
    refine ⟨z + q v,fun i hi j hj => ?_⟩
    have diff (i) (hi : i ∈ W) :
        sq x (p i) - sq (z + q v) (q i) = sq x (p v) - sq (z + q v) (q v) - 2 * t := by
      have a : (q i - q v) ⬝ᵥ z = (p i - p v) ⬝ᵥ (x-p v) - t * 1 := congrFun h ⟨i,hi⟩
      have d : sq (p i) (p v) = sq (q i) (q v) :=
        w.2.1 _ _ ⟨(mem_filter.mp hi).1,s.1.1,(mem_filter.mp hi).2.symm⟩
      rw [gram_sq _ _ (p v),gram_sq (z + q v) _ (q v),d,add_sub_cancel_right,
        dotProduct_comm (x-p v),dotProduct_comm z,a]
      ring
    linarith only [diff i hi,diff j hj]
  exact nz (full_span w.1 (s.1.2.1.degree s.1.1) u c (fun i _ => all (p i)))

theorem big (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p) : 5 ≤ (nbr G V v).card := by
  obtain ⟨b,k⟩ := nonradial s w out
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (contains w.1 (q := p) (fun _ _ _ => rfl) s.1.1)
    (fun e => k (e.symm ▸ delta_mem w s.1.1 b)))
  rw [Star.dim s.1 w.1 (fun _ _ _ => rfl)] at lt
  have bound := Submodule.finrank_lt (show space G V v p ≠ ⊤ from fun e => out (by rw [e]; trivial))
  rw [Module.finrank_pi,Fintype.card_coe] at bound
  omega

end Rigidity.E3.Mirror
