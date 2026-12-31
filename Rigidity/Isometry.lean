module

public import Rigidity.Geometry
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open Function Set Finset
open scoped ENNReal
namespace Rigidity
variable {d n : ℕ} {p : ℝ}

theorem linear_part (hp : 1 < p) (T : Point d ≃ Point d)
    (h : ∀ u v, measureP p (T u) (T v) = measureP p u v) :
    ∃ L : Point d →ₗ[ℝ] Point d, ∀ u, L u = T u - T 0 := by
  let q := ENNReal.ofReal p
  have hq : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have qp : 0 < q.toReal := by rw [hq]; linarith
  letI : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hp.le⟩
  let E := PiLp q (fun _ : Fin d => ℝ)
  let e : E ≃ₗ[ℝ] Point d := WithLp.linearEquiv q ℝ (Point d)
  let S : E ≃ E := (e.toEquiv.trans T).trans e.symm.toEquiv
  have eq (a b : E) : dist a b = measureP p (e a) (e b) ^ (1 / p) := by
    rw [PiLp.dist_eq_sum qp,hq]
    simp only [Real.dist_eq]
    rfl
  have iso : Isometry S := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    rw [eq,eq a b]
    change measureP p (e (e.symm (T (e a)))) (e (e.symm (T (e b)))) ^ _ = _
    rw [e.apply_symm_apply,e.apply_symm_apply,h]
  let A : E ≃ᵢ E := ⟨S,iso⟩
  refine ⟨e.toLinearMap.comp (A.toRealLinearIsometryEquiv.toLinearEquiv.toLinearMap.comp
    e.symm.toLinearMap),?_⟩
  intro u
  change e (A.toRealLinearIsometryEquiv (e.symm u)) = _
  rw [A.toRealLinearIsometryEquiv_apply,map_sub]
  change e (e.symm (T (e (e.symm u)))) - e (e.symm (T (e 0))) = _
  simp

def defect (p a b : ℝ) :=
  (p-2) * (|a+b|^p + |a-b|^p - 2 * (|a|^p + |b|^p))

theorem defect_zero (hp : 1 < p) (a b : ℝ) (h : a = 0 ∨ b = 0) : defect p a b = 0 := by
  rcases h with rfl|rfl <;> simp [defect,Real.zero_rpow (show p ≠ 0 by linarith)] <;> ring_nf <;> simp

theorem defect_pos (hp : 1 < p) (hne : p ≠ 2) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < defect p a b := by
  have diff : (a+b)^2 ≠ (a-b)^2 := by
    intro e
    apply mul_ne_zero ha hb
    nlinarith
  have mid : (1/2:ℝ) • (a+b)^2 + (1/2:ℝ) • (a-b)^2 = a^2+b^2 := by
    simp only [smul_eq_mul]
    ring
  have pw (t : ℝ) : (t^2 : ℝ) ^ (p/2) = |t| ^ p := by
    rw [← sq_abs t, ← Real.rpow_natCast_mul (abs_nonneg t)]
    norm_num; ring_nf
  have half : 0 < p/2 := by linarith
  unfold defect
  rcases lt_or_gt_of_ne hne with low|high
  · have hh := (Real.strictConcaveOn_rpow half (by linarith)).2
      (show (a+b)^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg _)) (show (a-b)^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg _))
      diff (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [mid] at hh
    simp only [pw,smul_eq_mul,smul_eq_mul] at hh
    have le := Real.rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg b) half.le (by linarith)
    rw [pw,pw] at le
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have hh := (strictConvexOn_rpow (p := p/2) (by linarith)).2
      (show (a+b)^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg _)) (show (a-b)^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg _))
      diff (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [mid] at hh
    simp only [pw,smul_eq_mul,smul_eq_mul] at hh
    have le := Real.add_rpow_le_rpow_add (sq_nonneg a) (sq_nonneg b) (p := p/2) (by linarith)
    rw [pw,pw] at le
    exact mul_pos (by linarith) (by linarith)

theorem sum_defect (a b : Point d) :
    ∑ i, defect p (a i) (b i) = (p-2) * (measureP p (a+b) 0 + measureP p (a-b) 0 -
      2 * (measureP p a 0 + measureP p b 0)) := by
  simp only [defect,measureP,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,sub_zero,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]

def unitDir (d : ℕ) (i : Fin d) : Point d := Pi.single i 1

theorem disjoint_images (hp : 1 < p) (hne : p ≠ 2)
    (L : Point d →ₗ[ℝ] Point d) (hL : ∀ a, measureP p (L a) 0 = measureP p a 0)
    {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    L (unitDir d i) k = 0 ∨ L (unitDir d j) k = 0 := by
  let a := unitDir d i
  let b := unitDir d j
  have hz : ∑ l, defect p (a l) (b l) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    apply defect_zero hp
    by_cases hi : l = i
    · right; simp [b,unitDir,Pi.single_apply,hi,hij]
    · left; simp [a,unitDir,Pi.single_apply,hi]
  have eq : ∑ l, defect p (L a l) (L b l) = 0 := by
    rw [sum_defect,← map_add,← map_sub,hL,hL,hL,hL,← sum_defect,hz]
  have nonneg (l : Fin d) (_ : l ∈ Finset.univ) : 0 ≤ defect p (L a l) (L b l) := by
    by_cases h : L a l = 0 ∨ L b l = 0
    · exact (defect_zero hp _ _ h).ge
    · push_neg at h
      exact (defect_pos hp hne h.1 h.2).le
  have hzero := (sum_eq_zero_iff_of_nonneg nonneg).mp eq k (Finset.mem_univ _)
  by_contra! neg
  exact (defect_pos hp hne neg.1 neg.2).ne' hzero


def signVal : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

theorem signs (hp : 1 < p) (hne : p ≠ 2)
    (L : Point d →ₗ[ℝ] Point d) (hL : ∀ a, measureP p (L a) 0 = measureP p a 0)
    (i k : Fin d) : ∃ c, signVal c = L (unitDir d i) k := by
  have hp0 : 0 < p := by linarith
  have norm (j : Fin d) : ∑ l, |L (unitDir d j) l| ^ p = 1 := by
    have e := hL (unitDir d j)
    simp only [measureP,Pi.zero_apply,sub_zero] at e
    rw [e,Finset.sum_eq_single j]
    · simp [unitDir]
    · intro l _ hl
      simp [unitDir,Pi.single_apply,hl,Real.zero_rpow hp0.ne']
    · simp
  have ex (j : Fin d) : ∃ l, L (unitDir d j) l ≠ 0 := by
    by_contra! h
    have e := norm j
    simp [h,Real.zero_rpow hp0.ne'] at e
  choose f hf using ex
  have inj : Injective f := by
    intro a b hab
    by_contra ne
    exact hf b (hab ▸ (disjoint_images hp hne L hL ne (f a)).resolve_left (hf a))
  by_cases hk : L (unitDir d i) k = 0
  · exact ⟨none,hk.symm⟩
  have e := norm i
  rw [Finset.sum_eq_single k] at e
  · have he : |L (unitDir d i) k| = 1 := by
      apply (Real.rpow_left_inj (abs_nonneg _) zero_le_one hp0.ne').mp
      rwa [Real.one_rpow]
    rcases eq_or_eq_neg_of_abs_eq (he.trans (abs_one.symm)) with h|h
    · exact ⟨some true,by simpa [signVal] using h.symm⟩
    · exact ⟨some false,by simpa [signVal] using h.symm⟩
  · intro l _ hl
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj l
    have jk : f i = k := by
      obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj k
      by_cases hi : i = a
      · rwa [hi]
      · exact False.elim (hf a ((disjoint_images hp hne L hL hi (f a)).resolve_left (ha.symm ▸ hk)))
    have ij : i ≠ j := fun h => hl (h ▸ jk)
    rw [(disjoint_images hp hne L hL ij (f j)).resolve_right (hf j),abs_zero,Real.zero_rpow hp0.ne']
  · simp

theorem finite_pinned (hp : 1 < p) (hne : p ≠ 2) (o : Fin n) (x : Config n d) :
    Set.Finite {y : Config n d | Congruent p x y ∧ y o = x o} := by
  let F : (Fin d → Fin d → Option Bool) → Config n d :=
    fun c j k => x o k + ∑ i, (x j i - x o i) * signVal (c i k)
  apply (Set.finite_range F).subset
  rintro y ⟨⟨T,hT,hy⟩,ho⟩
  obtain ⟨L,hL⟩ := linear_part hp T hT
  have iso (a) : measureP p (L a) 0 = measureP p a 0 := by
    rw [hL]
    simpa [measureP] using hT a 0
  choose c hc using signs hp hne L iso
  refine ⟨c,?_⟩
  funext j k
  have basis (a : Point d) : ∑ i, a i • unitDir d i = a := by
    ext l
    simp [Finset.sum_apply,unitDir,Pi.single_apply,mul_ite]
  have e := congrArg (fun z => L z k) (basis (x j - x o))
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at e
  unfold F
  simp only [hc]
  rw [e,map_sub,hL,hL,hy,hy,ho]
  simp only [Pi.sub_apply]
  ring

theorem Local.isolated {G : Graph n} {x : Config n d} (h : Local G p x)
    (hp : 1 < p) (hne : p ≠ 2) (o : Fin n) :
    ∃ U : Set (Config n d), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, Equivalent G p x y → y o = x o → y = x := by
  obtain ⟨U,hu,hx,hc⟩ := h
  let S := {y : Config n d | Congruent p x y ∧ y o = x o} \ {x}
  have hs : S.Finite := (finite_pinned hp hne o x).subset Set.diff_subset
  refine ⟨U ∩ Sᶜ,hu.inter hs.isClosed.isOpen_compl,⟨hx,fun h => h.2 rfl⟩,?_⟩
  intro y hy he ho
  by_contra ne
  exact hy.2 ⟨⟨hc y hy.1 he,ho⟩,ne⟩

end Rigidity
