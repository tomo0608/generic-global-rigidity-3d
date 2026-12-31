module

public import Rigidity.Euclidean3.Mirror.MirrorGeneric

@[expose] public section

/-! For a real functional L, shear the velocities by t L in one
spatial coordinate and transform points by the adjugate transpose.
Both signs of t can be chosen generic by countable avoidance along
this line. Their second difference recovers the rank-one form L². -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r d : Config n 4}

def unitVec : Point 4 := Pi.single 1 1
def dual (L : Form) : Point 4 := fun k => L (Pi.single k 1)
def scale (L : Form) (t : ℝ) := 1 + t * L unitVec
def tilt (L : Form) (t : ℝ) : Point 4 →ₗ[ℝ] Point 4 :=
  LinearMap.id + t • L.smulRight unitVec
def back (L : Form) (t : ℝ) : Point 4 →ₗ[ℝ] Point 4 :=
  scale L t • LinearMap.id - t • L.smulRight unitVec

def shear (L : Form) (t : ℝ) (y : Config n 4) : Config n 4 :=
  fun i => scale L t • y i - (t * y i 1) • dual L

lemma dual_apply (L : Form) (x : Point 4) : dual L ⬝ᵥ x = L x := by
  have e : (∑ i, x i • (Pi.single i 1 : Point 4)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [dotProduct_comm]
  calc
    _ = L (∑ i, x i • (Pi.single i 1 : Point 4)) := by simp [map_sum,dotProduct,dual]
    _ = _ := by rw [e]

lemma back_tilt (L : Form) (t : ℝ) (x : Point 4) :
    back L t (tilt L t x) = scale L t • x := by
  simp only [back,tilt,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul]
  ext k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,scale]
  ring

lemma shear_dot (L : Form) (t : ℝ) (y : Config n 4) (i) (x : Point 4) :
    shear L t y i ⬝ᵥ x = y i ⬝ᵥ back L t x := by
  simp only [shear,back,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,sub_dotProduct,smul_dotProduct,dual_apply,dotProduct_sub,
    dotProduct_smul,unitVec,dotProduct_single,smul_eq_mul]
  ring

def twist (L : Form) (t : ℝ) (x y : Point 4) := metric (tilt L t x) (tilt L t y)

lemma second (L : Form) (t : ℝ) (x y : Point 4) :
    twist L t x y + twist L (-t) x y - 2 * metric x y = 2 * t^2 * (L x * L y) := by
  simp [twist,tilt,metric,Fin.sum_univ_three,unitVec,Pi.single_apply]
  ring

lemma line_generic (hy : AlgebraicGeneric y) (L : Form) :
    ∃ t, t ≠ 0 ∧ scale L t ≠ 0 ∧ scale L (-t) ≠ 0 ∧
      AlgebraicGeneric (shear L t y) ∧ AlgebraicGeneric (shear L (-t) y) := by
  letI : Countable (Four.Poly n 4) := by
    let encode : Four.Poly n 4 → ((Four.Index n 4 →₀ ℕ) →₀ ℚ) := fun P =>
      ⟨P.support, fun m => P.coeff m, fun _ => MvPolynomial.mem_support_iff⟩
    apply Function.Injective.countable (f := encode)
    intro P Q eq
    exact MvPolynomial.ext P Q fun m => DFunLike.congr_fun eq m
  let idx := {P : Four.Poly n 4 // P ≠ 0}
  let g (P : idx) (t : ℝ) := Four.evaluate (shear L t y) P.val * Four.evaluate (shear L (-t) y) P.val
  have an (P : idx) (t : ℝ) : AnalyticAt ℝ (g P) t := by
    let u : Config n 4 := fun i => L unitVec • y i - y i 1 • dual L
    have line (s : ℝ) : shear L s y = y + s • u := by
      funext i k
      simp only [shear,u,scale,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    have l : AnalyticAt ℝ (fun s => shear L s y) t := by
      simp_rw [line]
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have r : AnalyticAt ℝ (fun s => shear L (-s) y) t := by
      simp_rw [line]
      exact analyticAt_const.add (analyticAt_id.neg.smul analyticAt_const)
    exact ((Four.analytic_eval P.val _).comp l).mul ((Four.analytic_eval P.val _).comp r)
  have dense (P : idx) : Dense {s | g P s ≠ 0} := by
    rw [dense_iff_inter_open]
    rintro U ho ⟨x,hx⟩
    by_contra bad
    have e : g P =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with s hs
      exact by_contra fun z => bad ⟨s,hs,z⟩
    have a : AnalyticOnNhd ℝ (g P) Set.univ := fun x _ => an P x
    have k := congrFun (a.eq_of_eventuallyEq (fun _ _ => analyticAt_const) e) 0
    have zero : shear L 0 y = y := by funext i; simp [shear,scale]
    have nz := (Four.eval_ne hy P.val).mpr P.property
    exact mul_ne_zero nz nz (by simpa only [g,neg_zero,zero] using k)
  have op (P : idx) : IsOpen {s | g P s ≠ 0} :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (an P x).continuousAt) continuous_const
  let U := {s : ℝ | s ≠ 0 ∧ scale L s ≠ 0 ∧ scale L (-s) ≠ 0}
  have ou : IsOpen U := by
    change IsOpen ({s : ℝ | s ≠ 0} ∩ ({s | scale L s ≠ 0} ∩ {s | scale L (-s) ≠ 0}))
    apply IsOpen.inter (isOpen_ne_fun continuous_id' continuous_const)
    exact IsOpen.inter (isOpen_ne_fun (by unfold scale; fun_prop) continuous_const)
      (isOpen_ne_fun (by unfold scale; fun_prop) continuous_const)
  have nu : U.Nonempty := by
    by_cases k : L unitVec = 0
    · exact ⟨1,by simp [U,scale,k]⟩
    refine ⟨2 / L unitVec,div_ne_zero (by norm_num) k,?_,?_⟩ <;>
      simp only [scale,neg_mul,div_mul_cancel₀ _ k] <;> norm_num
  obtain ⟨t,m,e⟩ := (dense_iInter_of_isOpen op dense).exists_mem_open ou nu
  refine ⟨t,e.1,e.2.1,e.2.2,?_,?_⟩
  · change Function.Injective (Four.evaluate _)
    rw [injective_iff_map_eq_zero]
    exact fun P h => by_contra fun k => (Set.mem_iInter.mp m ⟨P,k⟩) (by simp [g,h])
  change Function.Injective (Four.evaluate _)
  rw [injective_iff_map_eq_zero]
  exact fun P h => by_contra fun k => (Set.mem_iInter.mp m ⟨P,k⟩) (by simp [g,h])

end Rigidity.E3.Mirror
