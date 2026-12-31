module

public import Rigidity.Euclidean3.Geometry.Homogeneous
public import Rigidity.Euclidean3.Geometry.Constant

@[expose] public section

/-! An arbitrary algebraically generic Euclidean configuration admits
generic homogeneous representatives. Rational specializations of the scales
and the identity theorem avoid any choice of coordinates on a quotient. -/
noncomputable section
open Finset MvPolynomial Filter Topology
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {p : Config n 3}

def homogenize (p : Config n 3) : (Fin n → ℝ) →L[ℝ] Config n 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a i => a i • (Fin.cons 1 (p i) : Point 4)
    map_add' := by intros; funext; simp [add_mul]
    map_smul' := by intros; funext; simp [mul_assoc] }

@[simp] lemma hom_zero (p : Config n 3) (a : Fin n → ℝ) (i) : homogenize p a i 0 = a i := by
  change a i * (Fin.cons 1 (p i) : Point 4) 0 = _
  simp

@[simp] lemma hom_succ (p : Config n 3) (a : Fin n → ℝ) (i k) :
    homogenize p a i k.succ = a i * p i k := by
  change a i * (Fin.cons 1 (p i) : Point 4) k.succ = _
  simp

lemma hom_specialize (hp : AlgebraicGeneric p) (P : Four.Poly n 4)
    (all : ∀ a, Four.evaluate (homogenize p a) P = 0)
    (x : Config n 3) (b : Fin n → ℚ) :
    Four.evaluate (homogenize x (fun i => (b i : ℝ))) P = 0 := by
  let F : Four.Index n 4 → Four.Poly n 3 := fun e =>
    Fin.cases (C (b e.1)) (fun j => C (b e.1) * X (e.1,j)) e.2
  have eq (y : Config n 3) : Four.evaluate y (bind₁ F P) =
      Four.evaluate (homogenize y (fun i => (b i : ℝ))) P := by
    change aeval (flat y) (bind₁ F P) = aeval _ P
    rw [aeval_bind₁]
    congr 2
    funext e
    rcases e with ⟨i,k⟩
    cases k using Fin.cases <;> simp [F,flat]
  rw [← eq]
  have z := all (fun i => (b i : ℝ))
  rw [← eq] at z
  have r : bind₁ F P = 0 := by_contra fun h => (Four.eval_ne hp _).mpr h z
  rw [r,map_zero]

lemma dense_scale (hp : AlgebraicGeneric p) {P : Four.Poly n 4} (ne : P ≠ 0) :
    Dense {a | Four.evaluate (homogenize p a) P ≠ 0} := by
  have ha (x : Config n 3) (a : Fin n → ℝ) :
      AnalyticAt ℝ (fun b => Four.evaluate (homogenize x b) P) a :=
    (Four.analytic_eval P (homogenize x a)).comp ((homogenize x).analyticAt a)
  rw [dense_iff_inter_open]
  rintro U ho ⟨a,m⟩
  apply Classical.byContradiction
  intro bad
  have e : (fun b => Four.evaluate (homogenize p b) P) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [ho.mem_nhds m] with b hb
    exact by_contra fun k => bad ⟨b,hb,k⟩
  have an : AnalyticOnNhd ℝ (fun b => Four.evaluate (homogenize p b) P) Set.univ :=
    fun b _ => ha p b
  have z := an.eq_of_eventuallyEq (fun _ _ => analyticAt_const) e
  obtain ⟨y,hy⟩ := (Four.dense_algebraic n 4).nonempty
  change AlgebraicGeneric y at hy
  let x : Config n 3 := fun i k => y i k.succ / y i 0
  let c := fun i => y i 0
  have lift : homogenize x c = y := by
    funext i j
    cases j using Fin.cases with
    | zero => exact hom_zero x c i
    | succ k =>
      have nz : y i 0 ≠ 0 := hy.ne_zero (i,0)
      rw [hom_succ]
      simp [x,c,nz,mul_div_cancel₀]
  have dense := DenseRange.piMap (ι := Fin n) (X := fun _ => ℚ) (Y := fun _ => ℝ)
    (f := fun _ x => (x : ℝ)) (fun _ => Rat.denseRange_cast)
  have all : (fun b => Four.evaluate (homogenize x b) P) = fun _ => 0 :=
    dense.equalizer (continuous_iff_continuousAt.mpr fun a => (ha x a).continuousAt) continuous_const
      (funext fun b => hom_specialize hp P (congrFun z) x b)
  exact (Four.eval_ne hy _).mpr ne (by rw [← lift]; exact congrFun all c)

theorem generic_scale (hp : AlgebraicGeneric p) :
    ∃ a, AlgebraicGeneric (homogenize p a) ∧ ∀ i, a i ≠ 0 := by
  letI : Countable (Four.Poly n 4) := by
    let encode : Four.Poly n 4 → ((Four.Index n 4 →₀ ℕ) →₀ ℚ) := fun P =>
      ⟨P.support, fun m => P.coeff m, fun _ => MvPolynomial.mem_support_iff⟩
    apply Function.Injective.countable (f := encode)
    intro P Q eq
    exact MvPolynomial.ext P Q fun m => DFunLike.congr_fun eq m
  let U := fun P : {P : Four.Poly n 4 // P ≠ 0} => {a | Four.evaluate (homogenize p a) P.val ≠ 0}
  have op (P) : IsOpen (U P) := isOpen_ne_fun
    ((continuous_iff_continuousAt.mpr fun x => (Four.analytic_eval P.val x).continuousAt).comp
      (homogenize p).continuous) continuous_const
  obtain ⟨a,h⟩ := (dense_iInter_of_isOpen op (fun P => dense_scale hp P.property)).nonempty
  have g : AlgebraicGeneric (homogenize p a) := by
    change Function.Injective (Four.evaluate _)
    rw [injective_iff_map_eq_zero]
    exact fun P z => by_contra fun k => (Set.mem_iInter.mp h ⟨P,k⟩) z
  exact ⟨a,g,fun i => by simpa [flat] using g.ne_zero (i,0)⟩


def normalize4 (y : Config n 4) : Config n 3 := fun i k => y i k.succ / y i 0

lemma clear_scale (P : Four.Poly n 3) :
    ∃ A B : Four.Poly n 4, ∀ y : Config n 4, (∀ i, y i 0 ≠ 0) →
      Four.evaluate y B ≠ 0 ∧
      Four.evaluate y A = Four.evaluate y B * Four.evaluate (normalize4 y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,fun y _ => by simp [Four.evaluate]⟩
  | add P Q a b =>
    obtain ⟨A,B,h⟩ := a
    obtain ⟨E,F,k⟩ := b
    refine ⟨A * F + B * E,B * F,fun y nz => ?_⟩
    simp only [map_mul,map_add,(h y nz).2,(k y nz).2]
    exact ⟨mul_ne_zero (h y nz).1 (k y nz).1,by ring⟩
  | mul_X P i ih =>
    obtain ⟨A,B,h⟩ := ih
    refine ⟨A * X (i.1,i.2.succ),B * X (i.1,0),fun y nz => ?_⟩
    have x (r : Config n 4) (k : Fin 4) : Four.evaluate r (X (i.1,k)) = r i.1 k :=
      aeval_X _ _
    rw [map_mul,x,map_mul,x,map_mul,(h y nz).2,
      show Four.evaluate (normalize4 y) (X i) = y i.1 i.2.succ / y i.1 0 from aeval_X _ _]
    exact ⟨mul_ne_zero (h y nz).1 (nz _),by have := nz i.1; field_simp⟩

theorem normalized_generic {y : Config n 4} (hy : AlgebraicGeneric y) :
    ∃ (x : Config n 3) (a : Fin n → ℝ), AlgebraicGeneric x ∧ (∀ i, a i ≠ 0) ∧ y = homogenize x a := by
  have nz (i) : y i 0 ≠ 0 := hy.ne_zero (i,0)
  refine ⟨normalize4 y,fun i => y i 0,?_,nz,?_⟩
  · change Function.Injective (Four.evaluate _)
    rw [injective_iff_map_eq_zero]
    intro P h
    obtain ⟨A,B,m⟩ := clear_scale P
    have z : A = 0 := by
      apply (show Function.Injective (Four.evaluate y) from hy)
      rw [(m y nz).2,h,mul_zero,map_zero]
    obtain ⟨x,hx⟩ := generic_exists n
    have good : ∀ i, homogenize x 1 i 0 ≠ 0 := by simp
    have eq : normalize4 (homogenize x 1) = x := by ext; simp [normalize4]
    obtain ⟨u,k⟩ := m (homogenize x 1) good
    rw [z,map_zero,eq] at k
    exact by_contra fun ne => (Four.eval_ne hx P).mpr ne ((mul_eq_zero.mp k.symm).resolve_left u)
  funext i k
  cases k using Fin.cases with
  | zero => simp
  | succ j => simp [normalize4,mul_div_cancel₀ _ (nz i)]

end Rigidity.E3
