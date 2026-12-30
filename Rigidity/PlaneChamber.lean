import Rigidity.PlaneOneAxis
open Matrix Function Filter Topology Set MeasureTheory
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {x : Config n 2} {p : ℝ}

/-- Polynomial in the edge differences and the formal gradient entries. -/
def clearedMatrix (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) (z : Config n 2) (g : Slot G 2 → ℝ) :
    Matrix (Fin (n - cc G - 1)) (Fin (n - cc G - 1)) ℝ :=
  Matrix.of fun i j => cofactor e W g (fun f =>
    (∏ b ∈ Finset.univ.erase f, diff z (b,0)) * g (f,0) * delta (v j) f * delta (a i) f)

theorem cleared_eq (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ)
    (nz : ∀ f : Edge G, delta (axis x 0) f ≠ 0) :
    clearedMatrix e W a v x (weights G p x) =
      (∏ f : Edge G, diff x (f,0)) • stressTest (cofactor e W (weights G p x)) p (axis x 0) a v := by
  ext i j
  simp only [clearedMatrix,of_apply,Matrix.smul_apply,stressTest,laplace]
  rw [← map_smul]
  congr 1
  funext f
  rw [Pi.smul_apply,smul_eq_mul,← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
  change _ * slopeP p (delta (axis x 0) f) * _ * _ = _
  rw [← slope_factor (nz f)]
  change _ = (delta (axis x 0) f * _) * _
  ring

lemma analytic_det_curve {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun r => A r i j) t) :
    AnalyticAt ℝ (fun r => (A r).det) t := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro π _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_prod
  intro i _
  exact h _ _

theorem cleared_analytic (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) (b u : Config n 2) (t : ℝ)
    {g : ℝ → Slot G 2 → ℝ} (hg : ∀ i, AnalyticAt ℝ (fun r => g r i) t) :
    AnalyticAt ℝ (fun r : ℝ => (clearedMatrix e W a v (b + r • u) (g r)).det) t := by
  apply analytic_det_curve
  intro i j
  simp only [clearedMatrix,of_apply,cofactor,LinearMap.coe_mk,AddHom.coe_mk]
  apply analytic_det_curve
  intro l m
  simp only [updateCol_apply]
  by_cases hm : m = e
  · simp only [if_pos hm]
    apply AnalyticAt.mul _ analyticAt_const
    apply AnalyticAt.mul _ analyticAt_const
    apply AnalyticAt.mul _ (hg _)
    apply Finset.analyticAt_prod
    intro f _
    exact analytic_diff _ _ _ _
  simp only [if_neg hm,test,of_apply,rate]
  apply Finset.analyticAt_sum
  intro k _
  exact (hg _).mul analyticAt_const

lemma meet_analytic {S U : Set (Config n 2)} (cv : Convex ℝ S)
    (op : IsOpen U) (ne : (U ∩ S).Nonempty) {b : Config n 2} (hb : b ∈ S)
    {f : Config n 2 → ℝ} (hn : f b ≠ 0)
    (an : ∀ z u : Config n 2, ∀ t : ℝ, z + t • u ∈ S →
      AnalyticAt ℝ (fun r : ℝ => f (z + r • u)) t)
    (os : IsOpen S) : ∃ y ∈ U ∩ S, f y ≠ 0 := by
  obtain ⟨z,hz⟩ := ne
  let u := b - z
  let T := fun t : ℝ => z + t • u
  have c : Continuous T := by unfold T; fun_prop
  have t0 : T 0 = z := by simp [T]
  have t1 : T 1 = b := by simp [T,u]
  have seg : Icc (0:ℝ) 1 ⊆ T ⁻¹' S := by
    intro t ht
    have q := cv hz.2 hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    change z + t • (b - z) ∈ S
    rw [sub_smul,one_smul] at q
    rw [smul_sub,← add_sub_assoc,add_sub_right_comm]
    exact q
  have a : AnalyticOnNhd ℝ (f ∘ T) (Icc (0:ℝ) 1) := fun t ht => an z u t (seg ht)
  by_contra! fail
  have zero : f ∘ T =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [c.continuousAt.preimage_mem_nhds
      ((op.inter os).mem_nhds (show T 0 ∈ U ∩ S by rwa [t0]))] with t ht
    exact fail _ ht
  have q := a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) zero (right_mem_Icc.mpr zero_le_one)
  exact hn (by simpa [Function.comp_apply,t1] using q)

def ChamberWitness (G : Graph n) (p : ℝ) :=
  ∀ s : Slot G 2 → Bool, (region s).Nonempty → ∃ b ∈ region s, AxisWitness G p 0 b

theorem dense_of_chambers (w : ChamberWitness G p) : Dense {z | AxisWitness G p 0 z} := by
  rw [dense_iff_inter_open]
  intro U op ne
  obtain ⟨z,hz,hn⟩ := (strict_dense G 2).inter_open_nonempty U op ne
  let s := fun i : Slot G 2 => decide (diff z i < 0)
  have hs : z ∈ region s := by
    intro i
    rcases lt_or_gt_of_ne (hn i) with h|h
    · simp [s,h]
    · simp [s,not_lt.mpr h.le,h]
  obtain ⟨b,hb,nz,e,W,a,v,h⟩ := w s ⟨z,hs⟩
  let F := fun y => (clearedMatrix e W a v y (weights G p y)).det
  have nn : F b ≠ 0 := by
    unfold F
    rw [cleared_eq e W a v nz,det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => nz f)) h
  have an (x u : Config n 2) (t : ℝ) (ht : x + t • u ∈ region s) :
      AnalyticAt ℝ (fun r : ℝ => F (x + r • u)) t := by
    apply cleared_analytic
    intro i
    exact analytic_weight i x u t (mul_ne_zero_iff.mp (ht i).ne').2
  obtain ⟨y,⟨yu,ys⟩,hy⟩ := meet_analytic (region_convex s) op ⟨z,hz,hs⟩ hb nn an (region_open s)
  have yn : ∀ f : Edge G, delta (axis y 0) f ≠ 0 :=
    fun f => (mul_ne_zero_iff.mp (ys (f,0)).ne').2
  unfold F at hy
  rw [cleared_eq e W a v yn,det_smul] at hy
  exact ⟨y,yu,yn,e,W,a,v,right_ne_zero_of_mul hy⟩

def SignedWitness (G : Graph n) (m : ℕ) (σ : Slot G 2 → Bool) :=
  ∃ (b : Config n 2) (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ),
    (clearedMatrix e W a v b (Four.signedPower m σ b)).det ≠ 0

theorem chambers_integer (m : ℕ)
    (w : ∀ s : Slot G 2 → Bool, (region s).Nonempty →
      SignedWitness G m (fun i => decide (Even m) && s i)) :
    ChamberWitness G ((m : ℝ) + 1) := by
  intro s hs
  let σ := fun i => decide (Even m) && s i
  obtain ⟨b,e,W,a,v,h⟩ := w s hs
  let F := fun y => (clearedMatrix e W a v y (Four.signedPower m σ y)).det
  have an (z u : Config n 2) (t : ℝ) (_ : z + t • u ∈ (univ : Set (Config n 2))) :
      AnalyticAt ℝ (fun r : ℝ => F (z + r • u)) t := by
    apply cleared_analytic
    intro i
    exact analyticAt_const.mul ((analytic_diff i z u t).pow m)
  obtain ⟨y,⟨hy,_⟩,hn⟩ := meet_analytic convex_univ (region_open s)
    (by simpa using hs) (mem_univ b) (show F b ≠ 0 from h) an isOpen_univ
  have signs : Four.signs G m y = σ := by
    funext i
    have q := hy i
    cases he : s i
    · simp [he] at q
      simp [Four.signs,σ,he,not_lt.mpr q.le]
    · simp [he] at q
      simp [Four.signs,σ,he,q]
  have nz : ∀ f : Edge G, delta (axis y 0) f ≠ 0 :=
    fun f => (mul_ne_zero_iff.mp (hy (f,0)).ne').2
  unfold F at hn
  rw [← signs,← Four.weights_integer,cleared_eq e W a v nz,det_smul] at hn
  exact ⟨y,hy,nz,e,W,a,v,right_ne_zero_of_mul hn⟩

theorem global_of_chambers (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (w : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 → ChamberWitness C p) : Global G p x :=
  global_of_first_axis hp hne hx two red (fun C sub hc => dense_of_chambers (w C sub hc))
end Rigidity.Plane
