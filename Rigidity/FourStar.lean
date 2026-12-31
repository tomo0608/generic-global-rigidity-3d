module

public import Rigidity.FourGeneric

@[expose] public section

noncomputable section
open Function Matrix Finset MvPolynomial Filter Topology
open scoped Classical
namespace Rigidity.Four
variable {d : ℕ} {I : Type} [Fintype I]

abbrev Choice (I : Type) (d : ℕ) := I → Fin d

def samples (m : ℕ) (a : I → Point d) (z : Choice I d → Point d) :
    Matrix (Choice I d) (Choice I d) ℝ :=
  Matrix.of fun f i => ∏ j, (a j (f j) - z i (f j)) ^ m

def Interpolates (I : Type) [Fintype I] (d m : ℕ) : Prop :=
  ∃ (a : I → Point d) (z : Choice I d → Point d), (samples m a z).det ≠ 0

abbrev N (I : Type) [Fintype I] (d : ℕ) := Fintype.card (I ⊕ Choice I d)
def tag (I : Type) [Fintype I] (d : ℕ) := Fintype.equivFin (I ⊕ Choice I d)
def factor (x : Config (N I d) d) (π : Equiv.Perm (Choice I d)) : ℝ :=
  ∏ i, ∏ j, (x (tag I d (.inl j)) (π i j) - x (tag I d (.inr i)) (π i j))

def factorPoly (π : Equiv.Perm (Choice I d)) : Poly (N I d) d :=
  ∏ i, ∏ j, (X (tag I d (.inl j),π i j) - X (tag I d (.inr i),π i j))

lemma eval_factor (x : Config (N I d) d) (π : Equiv.Perm (Choice I d)) :
    evaluate x (factorPoly π) = factor x π := by
  simp [factor,factorPoly,evaluate,flat]

lemma factor_ne {x : Config (N I d) d} (hx : AlgebraicGeneric x)
    (π : Equiv.Perm (Choice I d)) : factor x π ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j _
  apply sub_ne_zero.mpr
  intro he
  have eq := flat_inj hx (a₁ := (tag I d (.inl j),π i j))
    (a₂ := (tag I d (.inr i),π i j)) he
  exact Sum.inl_ne_inr ((tag I d).injective (Prod.mk.inj eq).1)

lemma factor_inj {x : Config (N I d) d} (hx : AlgebraicGeneric x) :
    Injective (fun π : Equiv.Perm (Choice I d) => |factor x π|) := by
  intro π τ he
  change |factor x π| = |factor x τ| at he
  have eq : factorPoly π ^ 2 = factorPoly τ ^ 2 := by
    apply (show Injective (evaluate x) from hx)
    rw [map_pow,map_pow,eval_factor,eval_factor,← sq_abs,← sq_abs (factor x τ),he]
  apply Equiv.Perm.ext
  intro i
  funext j
  apply Classical.byContradiction
  intro ne
  let y : Config (N I d) d := fun v k => Sum.elim
    (fun b => if b = j ∧ k = π i j then (0:ℝ) else 1)
    (fun r => if r = i then (0:ℝ) else 2) ((tag I d).symm v)
  have hz : factor y π = 0 := by
    apply prod_eq_zero (mem_univ i)
    apply prod_eq_zero (mem_univ j)
    simp [y]
  have hn : factor y τ ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro r _
    apply prod_ne_zero_iff.mpr
    intro b _
    simp only [y,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    split_ifs with a h
    · subst r
      exact (ne (a.2.symm.trans (by rw [a.1]))).elim
    all_goals norm_num
  have t := congrArg (evaluate y) eq
  rw [map_pow,map_pow,eval_factor,eval_factor,hz,zero_pow (by decide : 2 ≠ 0)] at t
  exact (pow_ne_zero 2 hn) t.symm

theorem eventually_interpolates (I : Type) [Fintype I] (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, Interpolates I d m := by
  obtain ⟨x,hx⟩ := (dense_algebraic (N I d) d).nonempty
  let a : Equiv.Perm (Choice I d) → ℝ := fun π => (Equiv.Perm.sign π : ℤ)
  have hn : ∃ π, a π ≠ 0 := ⟨1,by simp [a]⟩
  filter_upwards [power_sum_ne a (factor x) hn (factor_ne hx) (factor_inj hx)] with m hm
  refine ⟨fun j => x (tag I d (.inl j)), fun i => x (tag I d (.inr i)), ?_⟩
  rw [Matrix.det_apply']
  simpa only [samples,Matrix.of_apply,Finset.prod_pow,a,factor] using hm


variable {n m : ℕ} {G : Graph n}

lemma common_samples (h : Interpolates I d m) {b : I → Fin n} (hb : Injective b)
    {U : Set (Config n d)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ x ∈ U, ∃ z, (samples m (x ∘ b) z).det ≠ 0 := by
  obtain ⟨a,z,hz⟩ := h
  obtain ⟨x,hx⟩ := hu
  let f := fun y : Config n d => (samples m (y ∘ b) z).det
  have ha : AnalyticOnNhd ℝ f Set.univ := by
    intro y _
    simp only [f,Matrix.det_apply',samples,Matrix.of_apply,Function.comp_apply]
    apply Finset.analyticAt_fun_sum
    intro π _
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro i _
    apply Finset.analyticAt_fun_prod
    intro j _
    have proj : AnalyticAt ℝ (fun u : Config n d => u (b j) (π i j)) y :=
      ((ContinuousLinearMap.proj (π i j) : Point d →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj (b j) : Config n d →L[ℝ] Point d)).analyticAt y
    exact (proj.sub (analyticAt_const (v := z i (π i j)))).pow m
  by_contra! bad
  have ev : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hx] with y hy using bad y hy z
  have all := ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) ev
  have he : extend b a (0 : Config n d) ∘ b = a := funext (hb.extend_apply a _)
  apply hz
  simpa only [f,he] using congrFun all (extend b a (0 : Config n d))

lemma product_star (T : Finset (Edge G)) (e : I ≃ ↥T) (u : Edge G → ℝ) :
    ∏ j, u (e j) = ∏ a ∈ T, u a := by
  rw [← T.prod_attach u]
  exact e.prod_comp (fun t => u t.val)

/-- Interpolate all products from the selected rows. Non-star rows are held fixed. -/
theorem star_replace (W : Edge G → Config n d) (T : Finset (Edge G)) (e : I ≃ ↥T)
    {g : Slot G d → ℝ} (hg : (test W g).det ≠ 0)
    {a : I → Point d} {z : Choice I d → Point d} (hz : (samples m a z).det ≠ 0)
    (q : Choice I d → Slot G d → ℝ) (u : I → Fin d → ℝ) (hu : ∀ j k, u j k ≠ 0)
    (off : ∀ i f, f ∉ T → ∀ k, q i (f,k) = g (f,k))
    (onStar : ∀ i j k, q i (↑(e j),k) = u j k * (a j k - z i k)^m) :
    ∃ i, (test W (q i)).det ≠ 0 := by
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((samples m a z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hz))
  obtain ⟨w,hw⟩ := surj (fun c => ∏ j, g (↑(e j),c j) / u j (c j))
  have rep (c : Edge G → Fin d) :
      ∑ i, w i * (∏ f, q i (f,c f)) = ∏ f, g (f,c f) := by
    let r := fun j => c (e j)
    have val := congrFun hw r
    change (∑ i, (∏ j, (a j (r j) - z i (r j))^m) * w i) =
      ∏ j, g (↑(e j),r j) / u j (r j) at val
    have nz : (∏ j, u j (r j)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hu _ _
    rw [prod_div_distrib] at val
    have rest (i) : (∏ f ∈ Tᶜ, q i (f,c f)) = ∏ f ∈ Tᶜ, g (f,c f) :=
      prod_congr rfl fun f hf => off i f (mem_compl.mp hf) _
    have one (i) : w i * (∏ f, q i (f,c f)) =
        ((∏ j, (a j (r j) - z i (r j))^m) * w i) *
          (∏ j, u j (r j)) * ∏ f ∈ Tᶜ, g (f,c f) := by
      rw [← prod_mul_prod_compl T,rest,← product_star T e]
      simp only [onStar,prod_mul_distrib,r]
      ring
    simp_rw [one]
    rw [← sum_mul,← sum_mul,val,div_mul_cancel₀ _ nz,← prod_mul_prod_compl T
      (fun f => g (f,c f)),← product_star T e]
  by_contra! bad
  apply hg
  calc
    (test W g).det = ∑ i, w i * (test W (q i)).det := by
      simp only [expansion,Finset.mul_sum]
      rw [Finset.sum_comm (s := (univ : Finset (Choice I d)))]
      apply sum_congr rfl
      intro c _
      rw [← rep c,Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [bad]

end Rigidity.Four
