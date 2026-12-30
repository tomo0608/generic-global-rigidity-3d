import Rigidity.PlaneDegree
open Filter Function Topology Set Matrix
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ}

lemma poly_det {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℝ → ℝ → Matrix ι ι ℝ}
    (h : ∀ i j, PolyCurve (fun t v => A t v i j)) :
    PolyCurve (fun t v => (A t v).det) := by
  simp only [Matrix.det_apply']
  apply PolyCurve.sum
  intro π _
  apply PolyCurve.mul (PolyCurve.const analyticAt_const)
  apply PolyCurve.prod
  intro i _
  exact h _ _

theorem cleared_poly (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) (x u : Config n 2) (c : ℝ)
    (g : ℝ → ℝ → Slot G 2 → ℝ) (hg : ∀ j, PolyCurve (fun t w => g t w j)) :
    PolyCurve (fun t w => (clearedMatrix e W a v (x + (t+c) • u) (g t w)).det) := by
  apply poly_det
  intro i j
  simp only [clearedMatrix,of_apply,cofactor,LinearMap.coe_mk,AddHom.coe_mk]
  apply poly_det
  intro l m
  simp only [updateCol_apply]
  by_cases hm : m = e
  · simp only [if_pos hm]
    apply PolyCurve.mul _ (PolyCurve.const analyticAt_const)
    apply PolyCurve.mul _ (PolyCurve.const analyticAt_const)
    apply PolyCurve.mul _ (hg _)
    apply PolyCurve.const
    apply Finset.analyticAt_prod
    intro f _
    exact (analytic_diff _ x u (0+c)).comp (f := fun t : ℝ => t+c)
      (analyticAt_id.add analyticAt_const)
  simp only [if_neg hm,test,of_apply,rate]
  apply PolyCurve.sum
  intro k _
  exact (hg _).mul (PolyCurve.const analyticAt_const)

def FormalWitness (G : Graph n) :=
  ∃ (b : Config n 2) (g : Slot G 2 → ℝ) (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ), (clearedMatrix e W a v b g).det ≠ 0

lemma cleared_cont (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) (g : Slot G 2 → ℝ) :
    Continuous (fun x => (clearedMatrix e W a v x g).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [clearedMatrix,of_apply,cofactor,LinearMap.coe_mk,AddHom.coe_mk]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro l m
  simp only [updateCol_apply]
  by_cases hm : m = e
  · simp only [if_pos hm,diff]
    fun_prop
  simp only [if_neg hm]
  exact continuous_const

theorem dense_separated (sep : Separated (p-1) (n - cc G - 1)) (w : FormalWitness G) :
    Dense {z | AxisWitness G p 0 z} := by
  obtain ⟨b,g,e,W,a,v,hn⟩ := w
  let F := fun z q => (clearedMatrix e W a v z q).det
  rw [dense_iff_inter_open]
  intro U op ne
  have an (z u : Config n 2) (t : ℝ) (_ : z + t • u ∈ (univ : Set (Config n 2))) :
      AnalyticAt ℝ (fun r : ℝ => F (z + r • u) g) t :=
    cleared_analytic e W a v z u t (fun _ => analyticAt_const)
  obtain ⟨y,⟨yu,_⟩,hy⟩ := meet_analytic (f := fun z => F z g) convex_univ op (by simpa using ne) (mem_univ b)
    (show F b g ≠ 0 from hn) an isOpen_univ
  have op' : IsOpen (U ∩ {z | F z g ≠ 0}) :=
    op.inter (isOpen_ne_fun (cleared_cont e W a v g) continuous_const)
  obtain ⟨x,⟨xu,xg⟩,u,hu,hp,hr⟩ := ray_in_open op' ⟨y,yu,hy⟩ G
  let r := fun i : Slot G 2 => -(diff x i / diff u i)
  let c := weights G p u
  let P := fun (t : ℝ) (q : Slot G 2 → ℝ) => F (x + t • u) (fun i => c i * q i)
  have ca (t : ℝ) (q : ℝ → Slot G 2 → ℝ) (hq : ∀ i, AnalyticAt ℝ (fun s => q s i) t) :
      AnalyticAt ℝ (fun s => P s (q s)) t := by
    apply cleared_analytic
    intro i
    exact analyticAt_const.mul (hq i)
  have lt (i) : r i < 0 := neg_neg_of_pos (hp i)
  have freq : ∃ᶠ t in 𝓝 (0:ℝ), P t (fun i => (t-r i)^(p-1)) ≠ 0 := by
    by_contra no
    rw [not_frequently] at no
    have z : P 0 (fun i => g i / c i) = 0 := by
      refine specialize_shifts (s := p-1) P ca ?_ r hr (fun i => g i / c i) Finset.univ 0
        (fun i _ => lt i) (by simpa using no) 0
      intro d i q hon off rel
      refine PolyBound.substitute (f := fun t v => P (t+d) (q t v)) ?_ sep rel
      apply cleared_bound e W a v x u d i (fun t v j => c j * q t v j)
      intro j
      apply PolyBound.left (PolyBound.const analyticAt_const)
      by_cases ji : j = i
      · subst j; simp only [hon,if_true]; exact PolyBound.var
      obtain ⟨f,hf,eq⟩ := off j ji
      simp only [eq]
      exact (PolyBound.const hf).mono (Nat.zero_le _)
    have eq : (fun i => c i * (g i / c i)) = g :=
      funext fun i => mul_div_cancel₀ _ (weights_ne i (hu i))
    apply xg
    simpa only [P,zero_smul,add_zero,eq] using z
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ray x u t ∈ U :=
    ((ray_cont x u).continuousAt (x := 0)).preimage_mem_nhds (op.mem_nhds (by simpa))
  have ev' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, r i < t := eventually_all.mpr fun i => lt_mem_nhds (lt i)
  obtain ⟨t,ht,ut,rt⟩ := (freq.and_eventually (ev.and ev')).exists
  have eq : weights G p (ray x u t) = fun i => c i * (t-r i)^(p-1) :=
    funext fun i => weights_ray i (hu i) (rt i)
  have nz (f : Edge G) : delta (axis (ray x u t) 0) f ≠ 0 := by
    change diff (ray x u t) (f,0) ≠ 0
    rw [diff_ray]
    have h := sub_pos.mpr (rt (f,0))
    have q := mul_ne_zero (hu (f,0)) h.ne'
    simpa only [r,sub_neg_eq_add,mul_add,mul_div_cancel₀ _ (hu (f,0)),mul_comm,add_comm] using q
  have h : F (ray x u t) (weights G p (ray x u t)) ≠ 0 := by rw [eq]; exact ht
  unfold F at h
  rw [cleared_eq e W a v nz,det_smul] at h
  exact ⟨_,ut,nz,e,W,a,v,right_ne_zero_of_mul h⟩

theorem dense_irrational (irr : Irrational p) (w : FormalWitness G) :
    Dense {z | AxisWitness G p 0 z} := by
  apply dense_separated _ w
  intro i j _ _ ne z
  have h : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have is : Irrational (p-1) := by simpa using irr.sub_intCast 1
  simpa [mul_sub] using (is.mul_intCast h).ne_int z

theorem global_irrational_of_formal (hp : 1 < p) (irr : Irrational p)
    {x : Config n 2} (hx : PGeneric p x) (two : TwoConnected G) (red : Redundant G 2)
    (w : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 → FormalWitness C) : Global G p x :=
  global_of_first_axis hp (by simpa using irr.ne_int 2) hx two red
    (fun C sub hc => dense_irrational irr (w C sub hc))
end Rigidity.Plane
