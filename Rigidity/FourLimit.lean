module

public import Rigidity.FourInteger
public import Rigidity.Local

@[expose] public section

noncomputable section
open Function Matrix Finset MvPolynomial Filter Topology
open scoped Classical
namespace Rigidity.Four

/-- Normalize the sum by the unique largest contributing base. -/
theorem power_sum_ne {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (hn : ∃ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hi : Injective (fun i => |b i|)) :
    ∀ᶠ m : ℕ in atTop, (∑ i, a i * b i ^ m) ≠ 0 := by
  let s := univ.filter (fun i => a i ≠ 0)
  obtain ⟨i,hi'⟩ := hn
  obtain ⟨j,hj,hmax⟩ := exists_max_image s (fun i => |b i|)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  have hj' : a j ≠ 0 := (mem_filter.mp hj).2
  have lim : Tendsto (fun m : ℕ => ∑ k, a k * (b k / b j)^m) atTop
      (𝓝 (∑ k, if k = j then a j else (0:ℝ))) := by
    apply tendsto_finsetSum
    intro k _
    by_cases eq : k = j
    · subst k
      simp [div_self (hb j)]
    rw [if_neg eq]
    by_cases nz : a k = 0
    · simp [nz]
    have lt : |b k| < |b j| := lt_of_le_of_ne
      (hmax k (mem_filter.mpr ⟨mem_univ _,nz⟩)) (fun he => eq (hi he))
    have small : |b k / b j| < 1 := by
      rw [abs_div,div_lt_one (abs_pos.mpr (hb j))]
      exact lt
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one small).const_mul (a k)
  simp only [sum_ite_eq',mem_univ,if_true] at lim
  filter_upwards [lim.eventually_ne hj'] with m hm hz
  apply hm
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hz, zero_div]

variable {n d : ℕ} {G : Graph n} {x : Config n d}

lemma flat_inj (hx : AlgebraicGeneric x) : Injective (flat x) := by
  intro i j e
  apply MvPolynomial.X_injective (R := ℚ)
  apply (show Injective (evaluate x) from hx)
  simpa [evaluate] using e

lemma strict_generic (hx : AlgebraicGeneric x) (i : Slot G d) : diff x i ≠ 0 := by
  intro hz
  have he := flat_inj hx (a₁ := (src i.1,i.2)) (a₂ := (dst i.1,i.2)) (sub_eq_zero.mp hz)
  exact i.1.property.1.ne (congrArg Prod.fst he)

def collapse (x : Config n d) (i : Slot G d) : Config n d :=
  fun v k => if (v,k) = (src i.1,i.2) then x (dst i.1) i.2 else x v k

lemma collapse_iff (hx : AlgebraicGeneric x) (i j : Slot G d) :
    diff (collapse x i) j = 0 ↔ j = i := by
  have ne : src j.1 ≠ dst j.1 := j.1.property.1.ne
  constructor
  · intro h
    change collapse x i (src j.1) j.2 - collapse x i (dst j.1) j.2 = 0 at h
    replace h := sub_eq_zero.mp h
    unfold collapse at h
    split_ifs at h with a b c
    · exact (ne (congrArg Prod.fst (a.trans b.symm))).elim
    · have eq := flat_inj hx (a₁ := (dst i.1,i.2)) (a₂ := (dst j.1,j.2)) h
      exact Prod.ext (edge_inj (Sym2.eq_iff.mpr (.inl
        ⟨(Prod.mk.inj a).1,(Prod.mk.inj eq).1.symm⟩))) (Prod.mk.inj a).2
    · have eq := flat_inj hx (a₁ := (src j.1,j.2)) (a₂ := (dst i.1,i.2)) h
      exact Prod.ext (edge_inj (Sym2.eq_iff.mpr (.inr
        ⟨(Prod.mk.inj eq).1,(Prod.mk.inj c).1⟩))) (Prod.mk.inj c).2
    · exact (ne (congrArg Prod.fst
        (flat_inj hx (a₁ := (src j.1,j.2)) (a₂ := (dst j.1,j.2)) h))).elim
  · rintro rfl
    simp [diff,collapse,ne.symm]

def base (x : Config n d) (c : Edge G → Fin d) : ℝ := ∏ e, diff x (e,c e)
def basePoly (c : Edge G → Fin d) : Poly n d :=
  ∏ e, (X (src e,c e) - X (dst e,c e))

lemma eval_base (x : Config n d) (c : Edge G → Fin d) :
    evaluate x (basePoly c) = base x c := by
  simp [evaluate,basePoly,base,flat,diff]

lemma base_inj (hx : AlgebraicGeneric x) :
    Injective (fun c : Edge G → Fin d => |base x c|) := by
  intro c f he
  change |base x c| = |base x f| at he
  have eq : basePoly c ^ 2 = basePoly f ^ 2 := by
    apply (show Injective (evaluate x) from hx)
    rw [map_pow,map_pow,eval_base,eval_base,← sq_abs,← sq_abs (base x f),he]
  funext e
  apply Classical.byContradiction
  intro h
  let y := collapse x (e,c e)
  have hz : base y c = 0 := prod_eq_zero (mem_univ e) ((collapse_iff hx _ _).mpr rfl)
  have hn : base y f ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a _
    unfold y
    rw [Ne,collapse_iff hx]
    rintro h'
    have ha : a = e := congrArg Prod.fst h'
    subst a
    exact h (Prod.mk.inj h').2.symm
  have t := congrArg (evaluate y) eq
  rw [map_pow,map_pow,eval_base,eval_base,hz,zero_pow (by decide : 2 ≠ 0)] at t
  exact (pow_ne_zero 2 hn) t.symm


def coeff (W : Edge G → Config n d) (c : Edge G → Fin d) : ℝ :=
  (Matrix.of (fun e f => diff (W f) (e,c e))).det

theorem expansion (W : Edge G → Config n d) (g : Slot G d → ℝ) :
    (test W g).det = ∑ c : Edge G → Fin d, coeff W c * ∏ e, g (e,c e) := by
  let B := fun (e : Edge G) (k : Fin d) (f : Edge G) => g (e,k) * diff (W f) (e,k)
  let L := (Matrix.detRowAlternating (n := Edge G) (R := ℝ)).toMultilinearMap
  have eq : test W g = Matrix.of (fun e => ∑ k, B e k) := by
    ext e f
    simp only [Matrix.of_apply, Finset.sum_apply, B, test, rate]
  rw [eq]
  change L (fun e => ∑ k, B e k) = _
  rw [L.map_sum (α := fun _ => Fin d) B]
  apply sum_congr rfl
  intro c _
  change L (fun e => g (e,c e) • (fun f => diff (W f) (e,c e))) = _
  rw [L.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

theorem specialization (hx : AlgebraicGeneric x)
    {W : Edge G → Config n d} {g : Slot G d → ℝ} (hw : (test W g).det ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ σ : Slot G d → Bool, (test W (signedPower m σ x)).det ≠ 0 := by
  apply eventually_all.mpr
  intro σ
  let a := fun c : Edge G → Fin d =>
    coeff W c * (∏ e, if σ (e,c e) then (-1:ℝ) else 1)
  have h : ∃ c, a c ≠ 0 := by
    rw [expansion] at hw
    obtain ⟨c,_,hc⟩ := exists_ne_zero_of_sum_ne_zero hw
    refine ⟨c,mul_ne_zero (left_ne_zero_of_mul hc) ?_⟩
    apply prod_ne_zero_iff.mpr
    intro e _
    split <;> norm_num
  have hb (c : Edge G → Fin d) : base x c ≠ 0 :=
    prod_ne_zero_iff.mpr fun e _ => strict_generic hx (e,c e)
  filter_upwards [power_sum_ne a (base x) h hb (base_inj hx)] with m hm
  rw [expansion]
  simpa only [a,base,signedPower,prod_mul_distrib,Finset.prod_pow,mul_assoc] using hm

theorem eventually_independent (G : Graph n) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : Config n d, AlgebraicGeneric x →
      (IndependentAt G ((m:ℝ)+1) x ↔ Forests G d) := by
  by_cases h : ∃ y : Config n d, AlgebraicGeneric y
  · obtain ⟨y,hy⟩ := h
    by_cases hf : Forests G d
    · obtain ⟨g,W,hw⟩ := forest_formal hf
      filter_upwards [specialization hy hw] with m hm x hx
      exact iff_of_true (generic_independent_of_witness m hx y ⟨W,hm _⟩) hf
    · exact Eventually.of_forall fun _ _ _ =>
        ⟨fun a => necessary_forests a,fun f => (hf f).elim⟩
  · exact Eventually.of_forall fun _ x hx => (h ⟨x,hx⟩).elim

theorem eventually_rigid [NeZero n] (G : Graph n) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : Config n d, AlgebraicGeneric x →
      (InfRigid G ((m:ℝ)+1) x ↔ Packs G d) := by
  by_cases h : ∃ y : Config n d, AlgebraicGeneric y
  · obtain ⟨y,hy⟩ := h
    by_cases hf : Packs G d
    · obtain ⟨H,le,g,⟨W,hw⟩,kill⟩ := tree_weights hf
      filter_upwards [specialization hy hw] with m hm x hx
      refine iff_of_true (InfRigid.mono (H := H) ?_ le) hf
      exact generic_infRigid_of_witness 0 m hx y (kills_transfer kill hw (hm _))
    · exact Eventually.of_forall fun _ _ _ =>
        ⟨fun a => a.packs,fun f => (hf f).elim⟩
  · exact Eventually.of_forall fun _ x hx => (h ⟨x,hx⟩).elim

end Rigidity.Four
