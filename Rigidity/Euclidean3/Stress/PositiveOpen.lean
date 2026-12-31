module

public import Mathlib.Algebra.Order.Star.Real
public import Rigidity.Euclidean3.Stress.StressSection

@[expose] public section

/-! The positive cone relative to the four affine coordinates is
open when a fixed set of four labels is used as a transversal. -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p : Config n 3}
  {N : Config n 3 → StressMatrix n}

lemma full_span_near (hp : AlgebraicGeneric p) (size : 4 ≤ W.card) :
    ∀ᶠ q in 𝓝 p, FullSpan W q := by
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq
    (show 3 ≤ (W.erase o).card by rw [card_erase_of_mem ho]; omega)
  let e := (equivFinOfCardEq card).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have hm (k) : f k ≠ o ∧ f k ∈ W := mem_erase.mp (sub (e k).property)
  have nz := frame_unit hp o f (fun _ _ h => e.injective (Subtype.ext h)) (fun i => (hm i).1)
  have c : Continuous (frame o f) := continuous_matrix fun i j => by simp only [frame,of_apply]; fun_prop
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at nz
  filter_upwards [c.matrix_det.continuousAt.eventually_ne nz] with q hq
  intro u c h
  apply mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
  rw [mulVec_zero]
  funext i
  change (q (f i) - q o) ⬝ᵥ u = 0
  rw [sub_dotProduct,h _ (hm i).2,h _ ho,sub_self]

lemma FullSpan.inj (span : FullSpan W p) (ne : W.Nonempty) :
    Function.Injective (affineMap W p) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨c,u,w⟩ h
  have val (i) (hi : i ∈ W) : c + p i ⬝ᵥ u = 0 := by
    simpa [affineMap,hi] using congrFun h i
  have uz := span u (-c) (fun i hi => by linarith [val i hi])
  obtain ⟨i,hi⟩ := ne
  have cz : c = 0 := by simpa [uz] using val i hi
  have wz : w = 0 := by
    funext a
    simpa [affineMap,mem_compl.mp a.property] using congrFun h a.val
  rw [cz,uz,wz]
  rfl

def PositiveOff (V W : Finset (Fin n)) (M : StressMatrix n) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i ∉ V \ W, x i = 0) → x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x

theorem positive_off_near (cn : Continuous N) (h : PositiveOff V W (N p)) :
    ∀ᶠ q in 𝓝 p, PositiveOff V W (N q) := by
  let K := Metric.sphere (0 : Fin n → ℝ) 1 ∩ {x : Fin n → ℝ | ∀ i ∉ V \ W, x i = 0}
  have kc : IsCompact K := by
    apply (isCompact_sphere _ _).inter_right
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  have c : Continuous (fun z : Config n 3 × (Fin n → ℝ) => z.2 ⬝ᵥ N z.1 *ᵥ z.2) := by
    have a := (cn.comp (continuous_fst (Y := Fin n → ℝ))).matrix_mulVec continuous_snd
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      ((continuous_apply i).comp a)
  have pos : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, 0 < x ⬝ᵥ N q *ᵥ x := by
    apply kc.eventually_forall_of_forall_eventually
    rintro x ⟨m,z⟩
    have ne : x ≠ 0 := by rintro rfl; simp at m
    exact (isOpen_lt continuous_const c).mem_nhds (show 0 < x ⬝ᵥ N p *ᵥ x from h x z ne)
  filter_upwards [pos] with q good
  intro x z ne
  have a : ‖x‖⁻¹ • x ∈ K := by
    constructor
    · simpa [Metric.mem_sphere] using (norm_smul_inv_norm (𝕜 := ℝ) ne)
    intro i hi
    simp [z i hi]
  have l := good _ a
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at l
  exact pos_of_mul_pos_right (pos_of_mul_pos_right l (by positivity)) (by positivity)


variable {M : StressMatrix n}

lemma Stress.positive_off (s : Stress G V p M) (hp : AlgebraicGeneric p)
    (sub : W ⊆ V) (size : W.card = 4) (psd : M.PosSemidef) (r : M.rank = V.card - 4) :
    PositiveOff V W M := by
  intro x z ne
  have ge := size.ge.trans (card_le_card sub)
  have sx : star x = x := by ext; simp
  have l := (Matrix.posSemidef_iff_dotProduct_mulVec.mp psd).2 x
  rw [sx] at l
  refine lt_of_le_of_ne l (fun eq => ne ?_)
  have k := (psd.dotProduct_mulVec_zero_iff (x := x)).mp (by rw [sx]; exact eq.symm)
  have a : AffineValues V p x := by
    rw [← affine_range,← s.kernel_eq hp ge r]
    exact LinearMap.mem_ker.mpr k
  have t := affine_vanish hp sub size.ge a (fun i hi => z _ (by simp [hi]))
  funext i
  by_cases m : i ∈ V
  · exact t i m
  exact z i (by simp [m])

lemma affine_split (_sub : W ⊆ V) (size : W.card = 4) (sp : FullSpan W p)
    (x : Fin n → ℝ) : ∃ y, AffineValues V p y ∧ ∀ i ∉ V \ W, (x - y) i = 0 := by
  have dim : Module.finrank ℝ (AffParams W) = Module.finrank ℝ (Fin n → ℝ) := by
    have le := card_le_univ W
    rw [Fintype.card_fin] at le
    simp only [AffParams,Point,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
      Fintype.card_fin,Fintype.card_coe,card_compl]
    omega
  have a := affine_range.mp ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    (sp.inj (card_pos.mp (by omega))) x)
  obtain ⟨c,u,h⟩ := a
  refine ⟨fun i => if i ∈ V then c + p i ⬝ᵥ u else x i,⟨c,u,fun i hi => if_pos hi⟩,?_⟩
  intro i hi
  by_cases m : i ∈ V
  · have k : i ∈ W := by_contra fun t => hi (mem_sdiff.mpr ⟨m,t⟩)
    simp [m,h i k]
  simp [m]

lemma Stress.positive_rank (s : Stress G V p M) (sub : W ⊆ V) (size : W.card = 4)
    (sp : FullSpan W p) (pos : PositiveOff V W M) :
    M.PosSemidef ∧ M.rank = V.card - 4 := by
  have split (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ M *ᵥ x ∧ (M *ᵥ x = 0 → AffineValues V p x) := by
    obtain ⟨y,a,h⟩ := affine_split sub size sp x
    have k := a.shared M s
    have e : (x-y) ⬝ᵥ M *ᵥ (x-y) = x ⬝ᵥ M *ᵥ x := by
      rw [mulVec_sub,k,sub_zero,sub_dotProduct,dotProduct_mulVec y M,← mulVec_transpose,
        s.symm.eq,k,zero_dotProduct,sub_zero]
    by_cases ne : x - y = 0
    · rw [sub_eq_zero.mp ne,k,dotProduct_zero]
      exact ⟨le_rfl,fun _ => a⟩
    have b := pos _ h ne
    rw [e] at b
    exact ⟨b.le,fun z => (b.ne (by rw [z,dotProduct_zero])).elim⟩
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => by rw [show star x = x by ext; simp]; exact (split x).1⟩,?_⟩
  · show Mᴴ = M
    rw [conjTranspose_eq_transpose_of_trivial,s.symm.eq]
  have eq : LinearMap.ker M.mulVecLin = LinearMap.range (affineMap V p) :=
    le_antisymm (fun x h => affine_range.mpr ((split x).2 h))
      (fun _ h => LinearMap.mem_ker.mpr ((affine_range.mp h).shared M s))
  have g : FullSpan V p := fun u c h => sp u c (fun i m => h i (sub m))
  have ge := size.ge.trans (card_le_card sub)
  have d := M.mulVecLin.finrank_range_add_finrank_ker
  rw [eq,Matrix.finrank_range_mulVecLin,LinearMap.finrank_range_of_inj (g.inj (card_pos.mp (by omega)))] at d
  have le := card_le_univ V
  rw [Fintype.card_fin] at le
  simp only [AffParams,Point,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
    Fintype.card_fin,Fintype.card_coe,card_compl] at d
  omega

end Rigidity.E3
