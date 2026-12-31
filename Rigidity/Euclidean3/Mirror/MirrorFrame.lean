module

public import Rigidity.Euclidean3.Mirror.MirrorMetric

@[expose] public section

/-! A frame carries the fixed triangle and the additional closed pairs
used to normalize the derivative. Scaling the points and the generator
preserves the differentiated equations. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r d t : Config n 4}

structure Frame (G : Graph n) (V W A : Finset (Fin n)) (y r : Config n 4)
    (a b : Fin n) : Prop extends Pencil G V W y r a b where
  sub : W ⊆ V
  subset : A ⊆ W
  large : 3 ≤ A.card
  fixed : Pinned A r
  closed : ∀ i ∈ W, r i ≠ 0 → ∀ j ∈ ({a,b} : Finset (Fin n)), sigma y r i j = 0

lemma Frame.ends (f : Frame G V W A y r a b) {j : Fin n} (hj : j ∈ ({a,b} : Finset _)) :
    j ∈ W := (insert_subset f.left (singleton_subset_iff.mpr f.right)) hj

lemma Aligned.frame (h : Aligned G V v p q L A a) {D E}
    (m : Directions V A v a p q D E) (jt : Source.jt44) (s : OneStep G V v)
    (hb : b ∈ L) (ne : a ≠ b) :
    Frame G (V.erase v) (nbr G V v) A (point p) (speed D p) a b := by
  refine ⟨(h.pencil m jt s hb ne).1,nbr_subset,h.asub,h.large,m.pin,fun i hi nz j hj => ?_⟩
  have mi : i ∈ L := by
    rw [h.split] at hi
    exact (mem_union.mp hi).resolve_right fun t => nz (m.pin _ t)
  have mj : j ∈ L := (insert_subset h.left (singleton_subset_iff.mpr hb)) hj
  have e := congrArg D (h.flat i mi j mj)
  rw [speed_rate,diff_sq,m.qfix i (nbr_subset (h.lsub mi)),m.qfix j (nbr_subset (h.lsub mj)),
    sub_self,dotProduct_zero,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

lemma scale_plane {c : Fin n → ℝ} (nc : ∀ i, c i ≠ 0)
    (ha : t a = c a • r a) (hb : t b = c b • r b) :
    plane t a b = plane r a b := by
  ext x
  simp only [plane,Submodule.mem_span_pair,ha,hb,smul_smul]
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨_,_,e⟩
  rintro ⟨i,j,e⟩
  exact ⟨i / c a,j / c b,by rw [div_mul_cancel₀ _ (nc a),div_mul_cancel₀ _ (nc b),e]⟩

lemma metric_smul (c d : ℝ) (x y : Point 4) :
    metric (c • x) (d • y) = c * d * metric x y := by
  simp only [metric,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Only the active vertices are constrained by the one-dimensional
motion space. Arbitrary off-set entries of the new motion are assigned
their own derivative for the vertex equation. -/
lemma Frame.multiple (f : Frame G V W A y r a b) (jet : MetricJet G V W y r a b metric d)
    {c : ℝ} (nc : c ≠ 0) (eq : ∀ i ∈ V, t i = c • r i)
    (out : ∀ i ∉ V, t i = 0) :
    Frame G V W A y t a b ∧ ∃ e, MetricJet G V W y t a b metric e := by
  let e : Config n 4 := fun i => if i ∈ V then (c*c) • d i else 0
  have pe := scale_plane (c := fun _ => c) (fun _ => nc)
    (eq a (f.sub f.left)) (eq b (f.sub f.right))
  have zero (i) (hi : i ∈ V) : t i = 0 ↔ r i = 0 := by rw [eq i hi,smul_eq_zero]; simp [nc]
  have sig (i) (hi : i ∈ V) (j) (hj : j ∈ V) : sigma y t i j = c * sigma y r i j := by
    simp only [sigma,eq i hi,eq j hj,dotProduct_smul,smul_eq_mul,mul_add]
  have two (i) (hi : i ∈ V) (j) (hj : j ∈ V)
      (k : sigma y d i j + 2 * metric (r i) (r j) = 0) :
      sigma y e i j + 2 * metric (t i) (t j) = 0 := by
    simp only [sigma,e,if_pos hi,if_pos hj,dotProduct_smul,smul_eq_mul,eq i hi,eq j hj,metric_smul]
    unfold sigma at k
    linear_combination c*c*k
  refine ⟨⟨⟨⟨fun i => ?_,fun i j h => by rw [sig _ h.1 _ h.2.1,f.motion.2 _ _ h,mul_zero]⟩,
    f.left,f.right,?_,?_,f.large.trans (card_le_card ?_),?_⟩,f.sub,f.subset,f.large,?_,?_⟩,
    e,fun i => ?_,fun i hi j hj h => two i hi j hj (jet.edge _ hi _ hj h),
    fun i hi n j hj => two i (f.sub hi) j (f.sub (f.ends hj))
      (jet.closed i hi (mt (zero _ (f.sub hi)).mpr n) j hj),?_,?_⟩
  · by_cases hi : i ∈ V
    · rw [eq _ hi,dotProduct_smul,f.motion.1 i,smul_zero]
    rw [out _ hi,dotProduct_zero]
  · rw [eq _ (f.sub f.right),dotProduct_smul]
    exact smul_ne_zero nc f.ab
  · rw [eq _ (f.sub f.left),dotProduct_smul]
    exact smul_ne_zero nc f.ba
  · exact fun i hi => mem_filter.mpr ⟨f.subset hi,(zero _ (f.sub (f.subset hi))).mpr (f.fixed i hi)⟩
  · intro i hi
    rw [pe,eq _ (f.sub hi)]
    exact Submodule.smul_mem _ _ (f.inside _ hi)
  · exact fun i hi => (zero _ (f.sub (f.subset hi))).mpr (f.fixed i hi)
  · intro i hi n j hj
    rw [sig _ (f.sub hi) _ (f.sub (f.ends hj)),
      f.closed i hi (mt (zero _ (f.sub hi)).mpr n) j hj,mul_zero]
  · by_cases hi : i ∈ V
    · simp only [e,if_pos hi,eq _ hi,dotProduct_smul,smul_eq_mul,metric_smul]
      linear_combination c*c*jet.vertex i
    simp [e,hi,out _ hi,metric]
  · intro i zi
    by_cases hi : i ∈ V
    · simp only [e,if_pos hi,jet.zero _ ((zero i hi).mp zi),smul_zero]
    exact if_neg hi
  intro i mi
  rw [pe] at mi ⊢
  by_cases hi : i ∈ V
  · rw [eq i hi] at mi
    have m : r i ∈ plane r a b := by simpa [smul_smul,nc] using Submodule.smul_mem _ c⁻¹ mi
    simp only [e,if_pos hi]
    exact Submodule.smul_mem _ _ (jet.inside i m)
  simp only [e,if_neg hi]
  exact Submodule.zero_mem _

end Rigidity.E3.Mirror
