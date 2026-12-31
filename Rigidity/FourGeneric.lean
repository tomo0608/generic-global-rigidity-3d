module

public import Rigidity.FourLimit
public import Rigidity.GenericRank
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

noncomputable section
open Function MvPolynomial Set Filter Topology
open scoped Classical
namespace Rigidity.Four
variable {n d : ℕ} {p : ℝ} {x : Config n d} {G : Graph n}

lemma analytic_eval (P : Poly n d) (x : Config n d) :
    AnalyticAt ℝ (fun y => evaluate y P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [evaluate,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
           exact analyticAt_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    have proj : AnalyticAt ℝ (fun y : Config n d => evaluate y (X i)) x := by
      simp only [evaluate,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
      exact ((ContinuousLinearMap.proj i.2 : Point d →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj i.1 : Config n d →L[ℝ] Point d)).analyticAt x
    simp only [map_mul]
    exact ha.mul proj

lemma dense_eval {P : Poly n d} (h : P ≠ 0) :
    Dense {x | evaluate x P ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  by_contra bad
  have hz : (fun y => evaluate y P) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact Classical.byContradiction fun h' => bad ⟨y,hy,h'⟩
  have ha : AnalyticOnNhd ℝ (fun y => evaluate y P) univ := fun y _ => analytic_eval P y
  have all := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz
  apply h
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply MvPolynomial.funext
  intro u
  rw [map_zero,map_zero,eval_map]
  exact congrFun all (fun v k => u (v,k))

theorem dense_algebraic (n d : ℕ) :
    Dense {x : Config n d | AlgebraicGeneric x} := by
  letI : Countable (Poly n d) := by
    let encode : Poly n d → ((Index n d →₀ ℕ) →₀ ℚ) := fun P =>
      ⟨P.support, fun m => P.coeff m, fun _ => MvPolynomial.mem_support_iff⟩
    apply Function.Injective.countable (f := encode)
    intro P Q eq
    exact MvPolynomial.ext P Q fun m => DFunLike.congr_fun eq m
  let U := fun P : {P : Poly n d // P ≠ 0} => {x | evaluate x P.val ≠ 0}
  have op : ∀ P, IsOpen (U P) := fun P => isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun x => (analytic_eval P.val x).continuousAt) continuous_const
  apply (dense_iInter_of_isOpen op (fun P => dense_eval P.property)).mono
  intro x hx
  change Injective (evaluate x)
  rw [injective_iff_map_eq_zero]
  exact fun P hz => Classical.byContradiction fun hn => (mem_iInter.mp hx ⟨P,hn⟩) hz

lemma def_eval (P : Poly n d) : DefFn p (fun x => evaluate x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro ι ρ t
    exact ⟨.eq (.rat a) t, by simp [evaluate,Formula.holds,Term.eval]⟩
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul]
    apply ha.mul
    intro ι ρ t
    exact ⟨.eq (.var (ρ i.1 i.2)) t, by simp [evaluate,Formula.holds,Term.eval,flat]⟩

theorem algebraic_of_pGeneric (hx : PGeneric p x) : AlgebraicGeneric x := by
  change Injective (evaluate x)
  rw [injective_iff_map_eq_zero]
  intro P hz
  exact Classical.byContradiction fun hn => (def_eval P).nonzero hx (dense_eval hn) hz


/-- One bound works for all labelled graphs of the given order and all configurations. -/
theorem uniform_integer [NeZero n] (d : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (G : Graph n) (x : Config n d), AlgebraicGeneric x →
      (IndependentAt G ((m:ℝ)+1) x ↔ Forests G d) ∧
      (InfRigid G ((m:ℝ)+1) x ↔ Packs G d) ∧
      (Packs G d → Local G ((m:ℝ)+1) x) := by
  apply eventually_atTop.mp
  apply eventually_all.mpr
  intro G
  filter_upwards [eventually_independent G d,eventually_rigid G d,
    eventually_gt_atTop (0 : ℕ)] with m hi hr hm x hx
  refine ⟨hi x hx,hr x hx,fun ht => ((hr x hx).mpr ht).localRigidity ?_ (strict_generic hx) 0⟩
  exact lt_add_of_pos_left _ (by exact_mod_cast hm)

lemma integer_form {p : ℝ} (hp : 1 < p) (hz : ∃ z : ℤ, p = z) :
    ∃ m : ℕ, p = (m:ℝ)+1 := by
  obtain ⟨z,rfl⟩ := hz
  have h : (1:ℤ) < z := by exact_mod_cast hp
  refine ⟨(z-1).toNat, ?_⟩
  have e : ((z-1).toNat : ℤ) + 1 = z := by rw [Int.toNat_of_nonneg (by omega)]; omega
  exact_mod_cast e.symm

/-- For fixed order and dimension the possible exceptions form a finite set of integers. -/
theorem finite_exceptions (n d : ℕ) [NeZero n] :
    ∃ M : ℕ, ∀ (p : ℝ), 1 < p → (∀ m : ℕ, m < M → p ≠ (m:ℝ)+1) →
      ∀ (G : Graph n) (x : Config n d), PGeneric p x →
      (IndependentAt G p x ↔ Forests G d) ∧
      (InfRigid G p x ↔ Packs G d) ∧ (Packs G d → Local G p x) := by
  obtain ⟨M,hM⟩ := uniform_integer (n := n) d
  refine ⟨M,?_⟩
  intro p hp he G x hx
  by_cases z : ∃ z : ℤ, p = z
  · obtain ⟨m,rfl⟩ := integer_form hp z
    exact hM m (le_of_not_gt (fun h => he m h rfl)) G x (algebraic_of_pGeneric hx)
  · have hi : ∀ z : ℤ, p ≠ z := fun t e => z ⟨t,e⟩
    exact ⟨generic_independent_nonint hp hi hx,generic_infRigid_nonint hp hi hx,
      generic_local_of_packs hp hi hx⟩

theorem all_signs_of_witness (o : Fin n) (m : ℕ)
    (h : ∀ σ : Slot G d → Bool, ∃ y : Config n d, Rigid (signedPower m σ y))
    (hx : AlgebraicGeneric x) : InfRigid G ((m:ℝ)+1) x := by
  obtain ⟨y,hy⟩ := h (signs G m x)
  exact generic_infRigid_of_witness o m hx y hy

theorem odd_power_transfer (o : Fin n) {m : ℕ} (hm : Odd m)
    (hx : AlgebraicGeneric x) (h : ∃ y : Config n d, InfRigid G ((m:ℝ)+1) y) :
    InfRigid G ((m:ℝ)+1) x := by
  obtain ⟨y,hy⟩ := h
  apply generic_infRigid_of_witness o m hx y
  have eq : signs G m x = signs G m y := by
    funext i
    simp [signs,Nat.not_even_iff_odd.mpr hm]
  rw [eq,← weights_integer]
  exact hy

end Rigidity.Four
