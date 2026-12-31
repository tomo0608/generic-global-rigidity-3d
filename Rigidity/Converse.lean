module

public import Rigidity.Regular

@[expose] public section

open Function Set Filter Topology
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ} {x y : Config n d}

lemma equivalent_of_measurements (h : measurements G p y = measurements G p x) :
    Equivalent G p x y := by
  intro i j hij
  rcases lt_or_gt_of_ne hij.ne with lt|gt
  · exact congrFun h.symm ⟨(i,j),lt,hij⟩
  · have e : measureP p (x j) (x i) = measureP p (y j) (y i) :=
      congrFun h.symm ⟨(j,i),gt,hij.symm⟩
    have s (a b : Point d) : measureP p a b = measureP p b a := by
      unfold measureP
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_sub_comm]
    rw [s,s (y i),e]

theorem Local.infRigid_of_regular (h : Local G p x) (hp : 1 < p) (hne : p ≠ 2)
    (hn : ∀ i : Slot G d, diff x i ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, rowRank G p y ≤ rowRank G p x) : InfRigid G p x := by
  intro u hu a b
  obtain ⟨c,c0,dc,hc⟩ := regular_curve hp hn hr hu
  obtain ⟨U,ho,hx,hi⟩ := h.isolated hp hne b
  let z := fun t : ℝ => fun i => c t i + (x b - c t b)
  have z0 : z 0 = x := by funext i; simp [z,c0]
  have cz : ContinuousAt z 0 := by
    have cc := dc.continuousAt
    apply continuousAt_pi.mpr
    intro i
    exact ((continuous_apply i).continuousAt.comp cc).add
      (continuousAt_const.sub ((continuous_apply b).continuousAt.comp cc))
  have tz : Tendsto z (𝓝 0) (𝓝 x) := z0 ▸ cz.tendsto
  have eq : (fun t => c t a - c t b) =ᶠ[𝓝 0] fun _ => x a - x b := by
    filter_upwards [hc,tz.eventually (ho.mem_nhds hx)] with t ht hm
    have fix : z t = x := by
      apply hi _ hm _ (by simp [z])
      intro i j hij
      rw [equivalent_of_measurements ht i j hij]
      simp [measureP,z]
    have e : c t a + (x b - c t b) = x a := congrFun fix a
    rw [← e]; abel
  have proj (i : Fin n) : HasDerivAt (fun t => c t i) (u i) 0 :=
    (ContinuousLinearMap.proj i : Config n d →L[ℝ] Point d).hasFDerivAt.comp_hasDerivAt 0 dc
  exact sub_eq_zero.mp (((proj a).sub (proj b)).unique
    ((hasDerivAt_const 0 (x a - x b)).congr_of_eventuallyEq eq))

lemma rank_le_of_transfer (ht : ∀ H : Graph n, H ≤ G → IndependentAt H p y → IndependentAt H p x) :
    rowRank G p y ≤ rowRank G p x := by
  obtain ⟨H,le,sp,ind⟩ := basis_rows G p y
  apply (rank_mono_spans sp).trans
  apply le_trans _ (rank_mono le)
  rw [rank_independent ind,rank_independent (ht H le ind)]

theorem generic_local_nonint [Nonempty (Fin n)] (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hx : PGeneric p x) : Local G p x ↔ Packs G d := by
  refine ⟨fun h => InfRigid.packs (h.infRigid_of_regular hp ?_ hx.strict ?_),
    generic_local_of_packs hp hs hx⟩
  · simpa using hs 2
  · exact Eventually.of_forall fun _ => rank_le_of_transfer fun _ _ hi =>
      (generic_independent_nonint hp hs hx).mpr (necessary_forests hi)

theorem noninteger_local_complete : Targets.NonintegerLocal := by
  intro n d hn _ G p hp hs x hx
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact generic_local_nonint hp hs hx

open Four in
theorem integer_local_iff [Nonempty (Fin n)] (m : ℕ) (hm : 2 ≤ m)
    (hx : AlgebraicGeneric x) :
    Local G ((m:ℝ)+1) x ↔ InfRigid G ((m:ℝ)+1) x := by
  have mm : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 1 < (m:ℝ)+1 := by linarith
  have hn (i : Slot G d) : diff x i ≠ 0 := by
    intro h
    have eq := Four.flat_inj hx (a₁ := (src i.1,i.2)) (a₂ := (dst i.1,i.2)) (sub_eq_zero.mp h)
    exact i.1.property.1.ne (congrArg Prod.fst eq)
  refine ⟨fun h => h.infRigid_of_regular hp (by linarith) hn ?_,
    fun h => h.localRigidity hp hn (Classical.arbitrary _)⟩
  filter_upwards [chamber hn] with y hy
  apply rank_le_of_transfer
  intro H le hi
  apply Four.generic_independent_of_witness m hx y
  have e : Four.signs H m x = Four.signs H m y := by
    funext i
    have q : diff y i < 0 ↔ diff x i < 0 :=
      (hy (⟨i.1.val,i.1.property.1,le i.1.property.2⟩,i.2)).2
    simp only [Four.signs,q]
  rw [e,← Four.weights_integer]
  exact hi
end Rigidity
