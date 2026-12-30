import Rigidity.AnalyticLevels
import Rigidity.PlaneExceptional
open Set Filter Function Topology Matrix Module MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

def gramDet (G : Graph n) (p : ℝ) (x : Config n 2) :=
  let A := Four.rowMatrix (weights G p x)
  (A * Aᵀ).det

lemma gram_ne : gramDet G p x ≠ 0 ↔ IndependentAt G p x :=
  (Four.gram_surj (Four.rowMatrix (weights G p x))).trans (Four.row_surj _)

lemma weight_an (i : Slot G 2) (h : diff x i ≠ 0) :
    AnalyticAt ℝ (fun z : Config n 2 => weights G p z i) x := by
  let f := fun z : Config n 2 => diff z i
  have an : AnalyticAt ℝ f x := (edgeCLM i).analyticAt x
  have scalar : AnalyticAt ℝ (slopeP p) (f x) := by
    rcases lt_or_gt_of_ne h with neg|pos
    · have ht : 0 < -f x := neg_pos.mpr neg
      have aa : AnalyticAt ℝ (fun z : ℝ => (-1:ℝ) * Real.exp (Real.log (-z) * (p-1))) (f x) :=
        analyticAt_const.mul ((analyticAt_id.neg.log ht).mul analyticAt_const).rexp
      apply aa.congr
      filter_upwards [gt_mem_nhds (show f x < 0 from neg)] with z hz
      have hn : z < 0 := hz
      rw [slopeP,if_pos hn,abs_of_neg hn,Real.rpow_def_of_pos (neg_pos.mpr hn)]
    · have ht : 0 < f x := pos
      have aa : AnalyticAt ℝ (fun z : ℝ => Real.exp (Real.log z * (p-1))) (f x) :=
        ((analyticAt_id.log ht).mul analyticAt_const).rexp
      apply aa.congr
      filter_upwards [lt_mem_nhds ht] with z hz
      have hn : 0 < z := hz
      rw [slopeP,if_neg (not_lt.mpr hn.le),one_mul,abs_of_pos hn,Real.rpow_def_of_pos hn]
  exact scalar.comp (f := f) an

lemma gram_an (nz : ∀ i : Slot G 2, diff x i ≠ 0) :
    AnalyticAt ℝ (gramDet G p) x := by
  have row (e : Edge G) (i : Fin n × Fin 2) :
      AnalyticAt ℝ (fun z => Four.rowMatrix (weights G p z) e i) x := by
    simp only [Four.rowMatrix,of_apply]
    apply AnalyticAt.sub
    · split_ifs
      · exact weight_an _ (nz _)
      · exact analyticAt_const
    · split_ifs
      · exact weight_an _ (nz _)
      · exact analyticAt_const
  unfold gramDet
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro π _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_prod
  intro i _
  simp only [Matrix.mul_apply,transpose_apply]
  apply Finset.analyticAt_sum
  intro j _
  exact (row _ _).mul (row _ _)

def level (G : Graph n) (p : ℝ) : Slot G 2 ⊕ (ℕ × ℕ) → Config n 2 → ℝ
  | .inl i => edgeCLM i
  | .inr a => jet (denseSeq (Config n 2) a.1) (gramDet G p) a.2

lemma level_cover (hp : 1 < p) (hne : p ≠ 2) (hf : Forests G 2)
    (bad : ¬ IndependentAt G p x) : ∃ i, RegularZero (level G p i) x := by
  by_cases nz : ∀ i : Slot G 2, diff x i ≠ 0
  · have dense : Dense {z : Config n 2 | gramDet G p z ≠ 0} :=
      (dense_universal n hp hne).mono fun z (h : Universal p z) => gram_ne.mpr (h _ hf)
    obtain ⟨i,hi⟩ := analytic_level_cover (gram_an nz)
      (of_not_not fun ne => bad (gram_ne.mp ne)) dense
    exact ⟨.inr i,hi⟩
  push_neg at nz
  obtain ⟨i,hi⟩ := nz
  refine ⟨.inl i,hi,(edgeCLM i).contDiff.contDiffAt,?_⟩
  change Surjective (fderiv ℝ (edgeCLM i) x)
  rw [(edgeCLM i).hasFDerivAt.fderiv]
  intro t
  refine ⟨t • spike (src i.1) i.2,?_⟩
  rw [map_smul,show edgeCLM i (spike _ _) = 1 from spike_src i,smul_eq_mul,mul_one]

def pinned (G : Graph n) (p : ℝ) (o : Fin n) (z : Config n 2) :=
  (measurements G p z,z o)

lemma pinned_deriv (hp : 1 < p) (o : Fin n) :
    HasFDerivAt (pinned G p o) ((derivAll G p x).prod
      (ContinuousLinearMap.proj o : Config n 2 →L[ℝ] Point 2)) x :=
  (all_strict hp).hasFDerivAt.prodMk (ContinuousLinearMap.proj o : Config n 2 →L[ℝ] Point 2).hasFDerivAt

lemma pinned_surj (hp : 1 < p) (o : Fin n) :
    Surjective (fderiv ℝ (pinned G p o) x) ↔ IndependentAt G p x := by
  rw [(pinned_deriv hp o).fderiv,IndependentAt,fullRows_iff_surjective]
  constructor
  · intro sur v
    obtain ⟨u,hu⟩ := sur (fun i => p * v i,0)
    refine ⟨u,?_⟩
    funext e
    have q : derivAll G p x u e = p * v e := congrFun (congrArg Prod.fst hu) e
    rw [deriv_apply] at q
    exact mul_left_cancel₀ (by linarith : p ≠ 0) q
  · rintro sur ⟨v,b⟩
    obtain ⟨u,hu⟩ := sur (fun i => v i / p)
    let a := fun i => u i + (b - u o)
    refine ⟨a,Prod.ext ?_ ?_⟩
    · change derivAll G p x a = v
      funext e
      have same : rate (weights G p x) a e = rate (weights G p x) u e := by
        simp [rate,diff,a]
      rw [deriv_apply,same,hu]
      exact mul_div_cancel₀ _ (by linarith)
    · change a o = b
      unfold a; abel

theorem critical_empty (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hf : Forests G 2) (size : ec G = 2*n-3) :
    interior (criticalValues G 2 p) = ∅ := by
  let o : Fin n := ⟨0,by omega⟩
  have dim : finrank ℝ (Config n 2) = finrank ℝ ((Edge G → ℝ) × Point 2) + 1 := by
    simp only [Config,Point,finrank_prod,finrank_pi_fintype,finrank_self,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    unfold ec at size
    omega
  have null := critical_null_of_cover dim (f := pinned G p o)
    (fun _ => (pinned_deriv hp o).differentiableAt) (level G p)
    (fun _ h => level_cover hp hne hf (fun ind => h ((pinned_surj hp o).mpr ind)))
  by_contra ne
  have op : IsOpen (interior (criticalValues G 2 p) ×ˢ (univ : Set (Point 2))) :=
    isOpen_interior.prod isOpen_univ
  have pos := op.measure_pos Measure.addHaar ((nonempty_iff_ne_empty.mpr ne).prod univ_nonempty)
  apply pos.ne'
  apply measure_mono_null _ null
  rintro ⟨v,b⟩ ⟨hv,_⟩
  obtain ⟨z,bad,eq⟩ := (show v ∈ criticalValues G 2 p from interior_subset hv)
  let y := fun i => z i + (b - z o)
  have same : weights G p y = weights G p z := by funext i; simp [weights,diff,y]
  refine ⟨y,?_,Prod.ext ?_ ?_⟩
  · intro h
    have i := (pinned_surj hp o).mp h
    unfold IndependentAt at i
    rw [same] at i
    exact bad i
  · change measurements G p y = v
    rw [← eq]
    funext e
    simp [measurements,measureP,y]
  · change y o = b
    unfold y; abel

theorem regular_deletion (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (ind : IndependentAt G p x) (size : ec G = 2*n-3)
    {y : Config n 2} (eq : measurements G p x = measurements G p y) :
    IndependentAt G p y :=
  regular_of_empty_interior hp hx ind
    (critical_empty hn hp hne (necessary_forests ind) size) eq

def pinnedFiber (G : Graph n) (p : ℝ) (x : Config n 2) (o : Fin n) :=
  {y | pinned G p o y = pinned G p o x}

theorem compact_regular_fiber (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (ind : IndependentAt G p x) (size : ec G = 2*n-3)
    (conn : G.Connected) (o : Fin n) :
    IsCompact (pinnedFiber G p x o) ∧
    ∀ y ∈ pinnedFiber G p x o,
      IndependentAt G p y ∧ Surjective (fderiv ℝ (pinned G p o) y) ∧
      finrank ℝ (LinearMap.ker (fderiv ℝ (pinned G p o) y).toLinearMap) = 1 ∧
      ∀ T : Point 2 ≃ Point 2, (∀ a b, measureP p (T a) (T b) = measureP p a b) →
        (∀ i, T (y i) = y i) → ∀ z, T z = z := by
  constructor
  · have eq : pinnedFiber G p x o = {y | Equivalent G p x y ∧ y o = x o} := by
      ext y
      constructor
      · intro hy
        change pinned G p o y = pinned G p o x at hy
        exact ⟨equivalent_of_measurements (congrArg Prod.fst hy),congrArg Prod.snd hy⟩
      · rintro ⟨hy,ho⟩
        exact Prod.ext (funext fun e => (hy _ _ e.property.2).symm) ho
    rw [eq]
    exact compact_pinned hp conn x o
  intro y hy
  change pinned G p o y = pinned G p o x at hy
  have iy := regular_deletion (y := y) hn hp hne hx ind size (congrArg Prod.fst hy.symm)
  have sur := (pinned_surj hp o).mpr iy
  refine ⟨iy,sur,?_,free_action hn hp ((rank_independent iy).trans size).ge⟩
  let A := (fderiv ℝ (pinned G p o) y).toLinearMap
  have d := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Surjective A from sur),finrank_top] at d
  simp only [Config,Point,finrank_prod,finrank_pi_fintype,finrank_self,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at d
  unfold ec at size
  change finrank ℝ (LinearMap.ker A) = 1
  change Fintype.card (Edge G) + 2 + finrank ℝ (LinearMap.ker A) = n * 2 at d
  omega

open SimpleGraph in
theorem deletion_component (hn : 3 ≤ n) (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (e : Edge G) (bad : ¬ Packs (G.deleteEdges {s(src e,dst e)}) 2)
    {A : Graph n} (le : A ≤ G.deleteEdges {s(src e,dst e)})
    (ind : IndependentAt A p x) (size : ec A = 2*n-3) (o : Fin n)
    {S : Set (Config n 2)} (sub : S ⊆ pinnedFiber A p x o)
    (conn : IsPreconnected S) (mem : x ∈ S) :
    S ⊆ pinnedFiber (G.deleteEdges {s(src e,dst e)}) p x o := by
  have eq (y) (hy : y ∈ S) : pinned A p o y = pinned A p o x := sub hy
  have m (y) (hy : y ∈ S) : measurements A p y = measurements A p x := congrArg Prod.fst (eq y hy)
  intro y hy
  refine Prod.ext ?_ (show y o = x o from congrArg Prod.snd (eq y hy))
  apply component_measurements hn hp le size bad conn _ _ hy mem
  · intro z hz
    exact regular_deletion hn hp hne hx ind size (m z hz).symm
  · exact fun a ha b hb => (m a ha).trans (m b hb).symm
end Rigidity.Plane
