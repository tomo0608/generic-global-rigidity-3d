module

public import Rigidity.Euclidean3.Mirror.MirrorTwist

@[expose] public section

/-! Theorem 14 (mirror exclusion), using only the JT type B obstruction
and CGT positive semidefinite stress existence. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
namespace Mirror
variable {n : ℕ} {G : Graph n} {V W A : Finset (Fin n)} {v a b : Fin n}
  {y r d x w : Config n 4} {t : ℝ} {L : Form}

def square (L : Form) (x y : Point 4) := L x * L y

lemma rank_one (nz : t ≠ 0)
    (p : MetricJet G V W y r a b (twist L t) x)
    (m : MetricJet G V W y r a b (twist L (-t)) w)
    (o : MetricJet G V W y r a b metric d) :
    ∃ e, MetricJet G V W y r a b (square L) e := by
  let c := 2*t^2
  have nc : c ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  let e := c⁻¹ • (x + w - (2 : ℝ) • d)
  have dot (i j) : c * (y i ⬝ᵥ e j) = y i ⬝ᵥ x j + y i ⬝ᵥ w j - 2 * (y i ⬝ᵥ d j) := by
    simp only [e,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,dotProduct_smul,dotProduct_sub,
      dotProduct_add,smul_eq_mul,mul_inv_cancel_left₀ nc]
  have eq (i j) : twist L t (r i) (r j) + twist L (-t) (r i) (r j) -
      2 * metric (r i) (r j) = c * square L (r i) (r j) := second L t _ _
  have pair (i j)
      (h : sigma y x i j + 2 * twist L t (r i) (r j) = 0)
      (g : sigma y w i j + 2 * twist L (-t) (r i) (r j) = 0)
      (z : sigma y d i j + 2 * metric (r i) (r j) = 0) :
      sigma y e i j + 2 * square L (r i) (r j) = 0 := by
    apply mul_left_cancel₀ nc
    rw [mul_zero,sigma,mul_add,mul_add,dot,dot]
    unfold sigma at h g z
    linarith only [h,g,z,eq i j]
  refine ⟨e,fun i => ?_,fun i hi j hj edge => pair i j (p.edge _ hi _ hj edge)
    (m.edge _ hi _ hj edge) (o.edge _ hi _ hj edge),
    fun i hi n j hj => pair i j (p.closed _ hi n _ hj) (m.closed _ hi n _ hj)
      (o.closed _ hi n _ hj),fun i h => ?_,fun i h => ?_⟩
  · apply mul_left_cancel₀ nc
    rw [mul_zero,mul_add,dot]
    linarith only [p.vertex i,m.vertex i,o.vertex i,eq i i]
  · simp only [e,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,p.zero i h,m.zero i h,o.zero i h,
      smul_zero,add_zero,sub_zero]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
    (p.inside _ h) (m.inside _ h)) (Submodule.smul_mem _ _ (o.inside _ h)))

lemma normalize (f : Frame G V W A y r a b)
    (jet : MetricJet G V W y r a b (square L) d) :
    ∃ e, Variation G V y r (plane r a b) L e ∧
      y b ⬝ᵥ e a + L (r b) * L (r a) = 0 ∧
      ∀ i ∈ W, r i ≠ 0 → ∀ j ∈ ({a,b} : Finset (Fin n)),
        sigma y e i j + 2 * L (r i) * L (r j) = 0 := by
  let c := (y b ⬝ᵥ d a + L (r b) * L (r a)) / (y b ⬝ᵥ r a)
  let e := d - c • r
  have dot (i j) : y i ⬝ᵥ e j = y i ⬝ᵥ d j - c * (y i ⬝ᵥ r j) := by
    simp only [e,Pi.smul_apply,Pi.sub_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have pair (i j) (fix : sigma y r i j = 0)
      (h : sigma y d i j + 2 * square L (r i) (r j) = 0) :
      sigma y e i j + 2 * L (r i) * L (r j) = 0 := by
    rw [sigma,dot,dot]
    unfold sigma square at *
    linear_combination h - c*fix
  refine ⟨e,⟨fun i => ?_,fun i hi j hj adj => pair i j (f.motion.2 _ _ ⟨hi,hj,adj⟩)
    (jet.edge i hi j hj adj),fun i _ z => ?_,fun i _ h => ?_⟩,?_,
    fun i hi n j hj => pair i j (f.closed _ hi n _ hj) (jet.closed _ hi n _ hj)⟩
  · rw [dot,f.motion.1 i,mul_zero,sub_zero]
    exact jet.vertex i
  · simp only [e,Pi.sub_apply,Pi.smul_apply,jet.zero i z,z,smul_zero,sub_zero]
  · exact Submodule.sub_mem _ (jet.inside i h) (Submodule.smul_mem _ _ h)
  rw [dot,show c * (y b ⬝ᵥ r a) = _ from div_mul_cancel₀ _ f.ba]
  ring

theorem all_directions (s : OneStep G V v)
    (good : ∀ y : Config n 4, AlgebraicGeneric y → GoodAt G (V.erase v) (nbr G V v) A a b y)
    (hy : AlgebraicGeneric y) : ∃ r, Stationary G (V.erase v) (nbr G V v) y r a b := by
  obtain ⟨r,d,f,idle,z⟩ := good y hy
  refine ⟨r,f.toPencil,fun L => ?_⟩
  obtain ⟨t,n,n₁,n₂,h₁,h₂⟩ := line_generic hy L
  obtain ⟨x,hx⟩ := twisted s f idle L n₁ h₁ (good _ h₁)
  obtain ⟨w,hw⟩ := twisted s f idle L n₂ h₂ (good _ h₂)
  obtain ⟨e,he⟩ := rank_one n hx hw z
  exact normalize f he

end Mirror

/-- Theorem 14, §8. -/
theorem mirror_exclusion (cgt : Source.cgt210) (jt : Source.jt44) : Statement.mirrorExclusion := by
  intro n G V v s p q w pl
  have out := Mirror.outside s w pl
  obtain ⟨q',L,A,a,h⟩ := Mirror.aligned s w out
  obtain ⟨b,hb,ne⟩ := exists_mem_ne (show 1 < L.card from h.small) a
  obtain ⟨D,E,m⟩ := h.directions s
  have f := h.frame m jt s hb ne.symm
  have k := h.metric_jet m jt s hb ne.symm
  apply Mirror.exclude cgt s (Mirror.big s w out)
  intro y hy
  obtain ⟨r,g⟩ := Mirror.all_directions s
    (fun _ h' => Mirror.generic_metric s w.1 f k h') hy
  exact ⟨r,a,b,g⟩

end Rigidity.E3
