import Rigidity.Necessity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Function Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace Rigidity

theorem isolate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {D : E →L[ℝ] F} {x : E} (h : HasStrictFDerivAt f D x)
    (inj : ∀ u : E, D u = 0 → u = 0) : ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
  letI := FiniteDimensional.complete ℝ E
  have ker : LinearMap.ker D.toLinearMap = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    exact (Submodule.mem_bot ℝ).mpr (inj u hu)
  obtain ⟨L,hl⟩ := LinearMap.exists_leftInverse_of_injective _ ker
  let B := LinearMap.toContinuousLinearMap L
  have eq : B.comp D = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    ext u
    exact LinearMap.congr_fun hl u
  have hd := B.hasStrictFDerivAt.comp x h
  rw [eq] at hd
  have inv := hd.eventually_left_inverse
  have e := inv.self_of_nhds
  filter_upwards [inv] with y hy eqy
  rw [eqy] at hy
  exact hy.symm.trans e

variable {n d : ℕ} {G : Graph n} {p : ℝ} {x : Config n d}

def edgeCLM (i : Slot G d) : Config n d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i.2 : Point d →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj (src i.1) : Config n d →L[ℝ] Point d) -
      ContinuousLinearMap.proj (dst i.1))

def derivRow (p : ℝ) (x : Config n d) (i : Slot G d) : Config n d →L[ℝ] ℝ :=
  (p * weights G p x i) • edgeCLM i

theorem strictRow (hp : 1 < p) (i : Slot G d) (hn : diff x i ≠ 0) :
    HasStrictFDerivAt (fun y : Config n d => |diff y i| ^ p) (derivRow p x i) x := by
  have hh : HasStrictFDerivAt (fun y => diff y i) (edgeCLM i) x :=
    (edgeCLM i).hasStrictFDerivAt
  unfold derivRow weights
  rcases lt_or_gt_of_ne hn with ht|ht
  · rw [if_pos ht]
    convert (hh.abs_of_neg ht).rpow_const (p := p) (.inr hp.le) using 1
    ext u
    simp
  · rw [if_neg (not_lt_of_ge ht.le), one_mul]
    exact (hh.abs_of_pos ht).rpow_const (.inr hp.le)

def measurements (G : Graph n) (p : ℝ) (x : Config n d) (e : Edge G) :=
  measureP p (x (src e)) (x (dst e))

def derivAll (G : Graph n) (p : ℝ) (x : Config n d) : Config n d →L[ℝ] (Edge G → ℝ) :=
  ContinuousLinearMap.pi fun e => ∑ k, derivRow p x (e,k)

theorem strictMeasurements (hp : 1 < p) (hn : ∀ i : Slot G d, diff x i ≠ 0) :
    HasStrictFDerivAt (measurements G p) (derivAll G p x) x := by
  exact hasStrictFDerivAt_pi.mpr fun e =>
    HasStrictFDerivAt.sum (u := Finset.univ) (A := fun k y => |diff y (e,k)|^p)
      (fun k _ => strictRow hp (e,k) (hn _))

theorem deriv_apply (u : Config n d) (e : Edge G) :
    derivAll G p x u e = p * rate (weights G p x) u e := by
  simp only [derivAll, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
    derivRow, ContinuousLinearMap.smul_apply, smul_eq_mul, rate, Finset.mul_sum, mul_assoc]
  rfl

theorem InfRigid.localRigidity (hr : InfRigid G p x) (hp : 1 < p)
    (hn : ∀ i : Slot G d, diff x i ≠ 0) (o : Fin n) : Local G p x := by
  let pin : Config n d →L[ℝ] Point d := ContinuousLinearMap.proj o
  have hd := (strictMeasurements hp hn).prodMk pin.hasStrictFDerivAt
  have inj : ∀ u, ((derivAll G p x).prod pin) u = 0 → u = 0 := by
    intro u hu
    have z : ∀ e, rate (weights G p x) u e = 0 := by
      intro e
      have hz : derivAll G p x u e = 0 := congrFun (congrArg Prod.fst hu) e
      rw [deriv_apply] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by linarith)
    funext i
    exact (hr u z i o).trans (show u o = 0 from congrArg Prod.snd hu)
  let align := fun y : Config n d => fun i => y i + (x o - y o)
  have fix : align x = x := by funext i; simp [align]
  have ca : Continuous align := by unfold align; fun_prop
  have lim : Tendsto align (𝓝 x) (𝓝 x) := by
    simpa only [fix] using ca.continuousAt (x := x) |>.tendsto
  have good := lim.eventually (isolate hd inj)
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp good
  refine ⟨U,ho,hx,?_⟩
  intro y hy eq
  have eq' : align y = x := by
    apply hU hy
    apply Prod.ext
    · change measurements G p (align y) = measurements G p x
      funext e
      unfold measurements
      rw [eq (src e) (dst e) e.property.2]
      simp [measureP,align]
    · change y o + (x o - y o) = x o
      abel
  refine ⟨Equiv.addRight (y o - x o), ?_, ?_⟩
  · intro a b
    simp [measureP]
  · intro i
    change x i + (y o - x o) = y i
    have he : y i + (x o - y o) = x i := congrFun eq' i
    rw [← he]
    abel

theorem dense_local [Nonempty (Fin n)] (hp : 1 < p) (hs : ∀ z : ℤ, p ≠ (z : ℝ))
    (ht : Packs G d) : Dense {x : Config n d | Local G p x} := by
  have ho : IsOpen {x : Config n d | ∀ i : Slot G d, diff x i ≠ 0} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (diff_cont i) continuous_const
  apply ((dense_infRigid hs ht).inter_of_isOpen_right (strict_dense G d) ho).mono
  intro x hx
  exact InfRigid.localRigidity hx.1 hp hx.2 (Classical.arbitrary _)

end Rigidity
