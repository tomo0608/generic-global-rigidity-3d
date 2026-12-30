import Rigidity.PlaneIrrational
open Matrix Function Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n}

def Balanced (g : Slot G 2 → ℝ) := ∀ u, ∑ i, rate g u i = 0

lemma cofactor_sum {g : Slot G 2 → ℝ} (h : Balanced g) (e : Edge G)
    (W : Edge G → Config n 2) (r : Edge G → ℝ) :
    cofactor e W g r = cofactor e W g (Pi.single e 1) * ∑ i, r i := by
  have zero (z : Edge G → ℝ) (hz : ∑ i, z i = 0) : cofactor e W g z = 0 := by
    let A := (test W g).updateCol e z
    have row : ∑ i, (1:ℝ) • A i = 0 := by
      funext j
      simp only [one_smul,Finset.sum_apply,A,updateCol_apply,Pi.zero_apply]
      by_cases he : j = e
      · simpa only [if_pos he] using hz
      simp only [if_neg he,test,of_apply]
      exact h _
    have q := det_updateRow_sum A e (fun _ => 1)
    rw [row,one_smul] at q
    change A.det = 0
    rw [← q]
    exact det_eq_zero_of_row_eq_zero e (by simp)
  have t := zero (r - (∑ i, r i) • (Pi.single e 1 : Edge G → ℝ)) (by
    simp [Finset.sum_sub_distrib,Pi.single_apply])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at t
  exact t.trans (mul_comm _ _)

theorem balanced_regular (hc : ForestCircuit G 2) (e : Edge G) :
    ∃ (g : Slot G 2 → ℝ) (W : Edge G → Config n 2), Balanced g ∧
      cofactor e W g (Pi.single e 1) ≠ 0 := by
  obtain ⟨x,hx⟩ := (dense_universal n (p := 3) (by norm_num) (by norm_num)).nonempty
  obtain ⟨W,hw⟩ := cofactor_one e (hx _ (hc.delete e))
  let a := weights G 3 x
  let L := cofactor e W a
  have eq : Equilibrium 3 x L := cofactor_eq hc e W _
  let d := fun i => L (Pi.single i 1)
  have ne (i) : d i ≠ 0 := by
    intro bad
    obtain ⟨u,t,hu⟩ := split_basis i (hx _ (hc.delete i)) (Pi.single e 1)
    have z := congrArg L hu
    change L (Pi.single i 1) = 0 at bad
    change L (Pi.single e 1) = 1 at hw
    rw [hw,map_add,eq u,map_smul,bad,smul_zero,zero_add] at z
    exact one_ne_zero z
  let g := fun i : Slot G 2 => d i.1 * a i
  have scale (u i) : rate g u i = d i * rate a u i := by
    simp [rate,g,Finset.mul_sum,mul_assoc,mul_add]
  refine ⟨g,W,?_,?_⟩
  · intro u
    have decomp : rowMap G 3 x u = ∑ i, rate a u i • (Pi.single i 1 : Edge G → ℝ) := by
      funext i
      change rate a u i = _
      simp [Finset.sum_apply,Pi.single_apply]
    have z := eq u
    rw [decomp,map_sum] at z
    simpa only [scale,d,map_smul,smul_eq_mul,mul_comm] using z
  · have mat : (test W g).updateCol e (Pi.single e 1) =
        diagonal d * (test W a).updateCol e (Pi.single e 1) := by
      ext i j
      rw [diagonal_mul,updateCol_apply,updateCol_apply]
      by_cases hj : j = e
      · by_cases hi : i = e
        · subst i; simp [hj,d,L,a,hw]
        · simp [hj,Pi.single_apply,hi]
      simp only [if_neg hj,test,of_apply,scale]
    change ((test W g).updateCol e (Pi.single e 1)).det ≠ 0
    rw [mat,det_mul,det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne i) (hw.trans_ne one_ne_zero)

def flowMatrix (g : Slot G 2 → ℝ) (b : Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) :=
  Matrix.of fun i j => ∑ f : Edge G,
    (∏ l ∈ Finset.univ.erase f, diff b (l,0)) * g (f,0) * delta (v j) f * delta (a i) f

theorem formal_of_flow (hc : ForestCircuit G 2) (e : Edge G)
    (g : Slot G 2 → ℝ) (hg : Balanced g) (b : Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) (det : (flowMatrix g b a v).det ≠ 0) :
    FormalWitness G := by
  obtain ⟨q,W,hq,ne⟩ := balanced_regular hc e
  let f := fun t : ℝ => fun i : Slot G 2 => (1-t) * g i + t * q i
  have hf (t) : Balanced (f t) := by
    intro u
    have eq (i : Edge G) : rate (f t) u i = (1-t) * rate g u i + t * rate q u i := by
      simp only [rate,f,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,hg u,hq u,mul_zero,add_zero]
  have ct : Continuous (fun t => (flowMatrix (f t) b a v).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [flowMatrix,of_apply,f]
    fun_prop
  let F := fun t => cofactor e W (f t) (Pi.single e 1)
  have an : AnalyticOnNhd ℝ F univ := by
    intro t _
    simp only [F,cofactor,LinearMap.coe_mk,AddHom.coe_mk]
    apply analytic_det_curve
    intro i j
    simp only [updateCol_apply]
    by_cases hj : j = e
    · simp only [if_pos hj]
      exact analyticAt_const
    simp only [if_neg hj,test,of_apply,rate]
    apply Finset.analyticAt_sum
    intro k _
    exact ((((analyticAt_const.sub analyticAt_id).mul analyticAt_const).add
      (analyticAt_id.mul analyticAt_const))).mul analyticAt_const
  have fr : ∃ᶠ t in 𝓝 (0:ℝ), F t ≠ 0 := by
    by_contra no
    have z : ∀ᶠ t in 𝓝 (0:ℝ), F t = 0 := by simpa [not_frequently] using no
    have one := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) z (mem_univ 1)
    exact ne (by simpa [F,f] using one)
  have d : (flowMatrix (f 0) b a v).det ≠ 0 := by simpa [f] using det
  obtain ⟨t,ht,dt⟩ := (fr.and_eventually (ct.continuousAt.eventually_ne d)).exists
  refine ⟨b,f t,e,W,a,v,?_⟩
  have eq : clearedMatrix e W a v b (f t) = F t • flowMatrix (f t) b a v := by
    ext i j
    exact cofactor_sum (hf t) e W _
  rw [eq,det_smul]
  exact mul_ne_zero (pow_ne_zero _ ht) dt
end Rigidity.Plane
