module

public import Rigidity.Conull

@[expose] public section

open Filter Topology Function
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ}

lemma pair_pow {a b c e : ℕ} (eq : (2:ℝ)^a + 2^b = 2^c + 2^e) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  have bound (i j k : ℕ) (hi : i < k) (hj : j < k) :
      (2:ℝ)^i + 2^j ≤ 2^k := by
    have z := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show max i j + 1 ≤ k by omega)
    rw [pow_succ] at z
    linarith [pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (le_max_left i j),
      pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (le_max_right i j)]
  have inj := (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  by_cases h : a = c
  · subst c; exact .inl ⟨rfl,inj (add_left_cancel eq)⟩
  by_cases i : a = e
  · subst e; rw [add_comm (2^c:ℝ)] at eq; exact .inr ⟨rfl,inj (add_left_cancel eq)⟩
  by_cases j : b = c
  · subst c; rw [add_comm (2^b:ℝ)] at eq; exact .inr ⟨inj (add_right_cancel eq),rfl⟩
  by_cases k : b = e
  · subst e; exact .inl ⟨inj (add_right_cancel eq),rfl⟩
  have z (l : ℕ) : 0 < (2:ℝ)^l := by positivity
  have cases : (a < c ∧ b < c) ∨ (a < e ∧ b < e) ∨ (c < a ∧ e < a) ∨ (c < b ∧ e < b) := by omega
  rcases cases with q|q|q|q <;> linarith [bound _ _ _ q.1 q.2,z a,z b,z c,z e]

def binary (h : Fin n × Fin d → ℕ) : Config n d := fun i k => 2 ^ h (i,k)
def squareCfg (a : Config n d) : Config n d := fun i k => (a i k)^2
def root (a : Config n d) (i : Slot G d) := -(diff a i / diff (squareCfg a) i)

lemma binary_line (h : Fin n × Fin d → ℕ) (hh : Injective h) (G : Graph n) :
    (∀ i : Slot G d, diff (squareCfg (binary h)) i ≠ 0 ∧ root (binary h) i < 0) ∧
    Injective (root (G := G) (binary h)) := by
  let a := binary h
  let s := fun i : Slot G d => a (src i.1) i.2 + a (dst i.1) i.2
  have pos (i) : 0 < s i := by unfold s a binary; positivity
  have prop (i : Slot G d) : diff (squareCfg a) i ≠ 0 ∧ root a i = -(s i)⁻¹ := by
    have ne : diff a i ≠ 0 := by
      intro he
      have e := (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
        (a₁ := h (src i.1,i.2)) (a₂ := h (dst i.1,i.2)) (sub_eq_zero.mp he)
      exact i.1.property.1.ne (congrArg Prod.fst (hh e))
    have eq : diff (squareCfg a) i = diff a i * s i := by
      simp only [diff,squareCfg,s]; ring
    unfold root
    rw [eq]
    exact ⟨mul_ne_zero ne (pos i).ne',by rw [div_mul_eq_div_div,div_self ne,one_div]⟩
  refine ⟨fun i => ⟨(prop i).1,?_⟩,?_⟩
  · change root a i < 0
    rw [(prop i).2]; exact neg_neg_of_pos (inv_pos.mpr (pos i))
  intro i j he
  change root a i = root a j at he
  rw [(prop i).2,(prop j).2,neg_inj,inv_inj] at he
  unfold s a binary at he
  rcases pair_pow he with q|q
  · have l := hh q.1
    have r := hh q.2
    have a1 : src i.1 = src j.1 := congrArg (fun z : Fin n × Fin d => z.1) l
    have a2 : dst i.1 = dst j.1 := congrArg (fun z : Fin n × Fin d => z.1) r
    have a3 : i.2 = j.2 := congrArg (fun z : Fin n × Fin d => z.2) l
    exact Prod.ext (Subtype.ext (Prod.ext a1 a2)) a3
  · have lt : src i.1 < dst i.1 := i.1.property.1
    rw [show src i.1 = dst j.1 from congrArg Prod.fst (hh q.1),
      show dst i.1 = src j.1 from congrArg Prod.fst (hh q.2)] at lt
    exact (not_lt_of_ge j.1.property.1.le lt).elim

lemma line_independent (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hf : Forests G d)
    (h : Fin n × Fin d → ℕ) (hh : Injective h) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), IndependentAt G p (ray (binary h) (squareCfg (binary h)) t) := by
  obtain ⟨g,W,hw⟩ := forest_formal hf
  obtain ⟨good,inj⟩ := binary_line h hh G
  let r := root (G := G) (binary h)
  let c := weights G p (squareCfg (binary h))
  let P := fun u : Slot G d → ℝ => (test W (fun i => c i * u i)).det
  have ma : MultiAffine P := (test_multi W).scale c
  have nz : P (fun i => g i / c i) ≠ 0 := by
    have eq : (fun i => c i * (g i / c i)) = g :=
      funext fun i => mul_div_cancel₀ _ (weights_ne i (good i).1)
    unfold P
    rwa [eq]
  have hs' : ∀ z : ℤ, p-1 ≠ (z : ℝ) := by
    intro z e
    apply hs (z+1)
    push_cast
    linarith
  let f := fun t : ℝ => fun i => (t-r i)^(p-1)
  have fr := ma.line_nonvanishing hs' r inj nz 0 (fun i => (good i).2)
  have an : AnalyticAt ℝ (fun t => P (f t)) 0 :=
    ma.analytic_curve Finset.univ f 0 (fun i _ => analytic_shift_pow (good i).2 _) (by simp)
  have ev := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun hz => fr (hz.mono fun _ he hn => hn he))
  filter_upwards [ev.filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with t ht ht0
  refine ⟨W,?_⟩
  have eq : weights G p (ray (binary h) (squareCfg (binary h)) t) = fun i => c i * f t i :=
    funext fun i => weights_ray i (good i).1 ((good i).2.trans ht0)
  rw [eq]
  exact ht

lemma independent_scale {x : Config n d} (hx : IndependentAt G p x) {m : ℝ} (hm : 0 < m) :
    IndependentAt G p (m • x) := by
  have eq (i : Slot G d) : weights G p (m • x) i = m^(p-1) * weights G p x i := by
    have e : diff (m • x) i = m * diff x i := by
      simp [diff,mul_sub]
    unfold weights
    rw [e,abs_mul,abs_of_pos hm,Real.mul_rpow hm.le (abs_nonneg _)]
    by_cases ht : diff x i < 0
    · rw [if_pos ht,if_pos (mul_neg_of_pos_of_neg hm ht)]; ring
    · rw [if_neg ht,if_neg (not_lt.mpr (mul_nonneg hm.le (not_lt.mp ht)))]; ring
  apply fullRows_iff_surjective.mpr
  intro b
  obtain ⟨u,hu⟩ := fullRows_iff_surjective.mp hx (fun e => b e / m^(p-1))
  refine ⟨u,?_⟩
  funext e
  have a : rate (weights G p (m • x)) u e = m^(p-1) * rate (weights G p x) u e := by
    simp only [rate,eq,Finset.mul_sum,mul_assoc]
  rw [a,hu]
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hm _).ne'

def integralCfg (h : Fin n × Fin d → ℕ) (M : ℕ) : Config n d :=
  fun i k => ((M * 2^h (i,k) + (2^h (i,k))^2 : ℕ) : ℝ)

theorem explicit_maximum (hs : ∀ z : ℤ, p ≠ (z : ℝ))
    (h : Fin n × Fin d → ℕ) (hh : Injective h) :
    ∀ᶠ M : ℕ in atTop, ∀ G : Graph n, MaxRank G p (integralCfg h M) ∧
      IsLeast {r : ℕ | ∃ T : Graph n, T ≤ G ∧ r = ec G - ec T + (n - cc T) * d}
        (rowRank G p (integralCfg h M)) := by
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), Universal p (ray (binary h) (squareCfg (binary h)) t) := by
    unfold Universal
    apply eventually_all.mpr
    intro G
    by_cases hf : Forests G d
    · exact (line_independent hs hf h hh).mono fun _ hi _ => hi
    · exact Eventually.of_forall fun _ he => (hf he).elim
  have lim : Tendsto (fun M : ℕ => (M:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually ev,eventually_gt_atTop 0] with M he hm
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have eq : integralCfg h M = (M:ℝ) • ray (binary h) (squareCfg (binary h)) (M:ℝ)⁻¹ := by
    funext i k
    simp only [integralCfg,Pi.smul_apply,smul_eq_mul,ray,squareCfg,binary]
    push_cast
    rw [mul_add,← mul_assoc, mul_inv_cancel₀ mp.ne',one_mul]
  have all : Universal p (integralCfg h M) := by
    rw [eq]
    exact fun G hf => independent_scale (he G hf) mp
  intro G
  exact ⟨fun _ => rank_le_of_transfer fun H _ hi => all H (necessary_forests hi),rank_minimum all G⟩
end Rigidity
