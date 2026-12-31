module

public import Rigidity.Euclidean3.Mirror.MirrorTransfer

@[expose] public section

/-! The stationary Euclidean variation at every generic homogeneous
tuple. Pinning a triangle gives the uniqueness needed to transport the
generator before transporting the linear equations for its derivative. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r d : Config n 4}

def Idle (V : Finset (Fin n)) (r : Config n 4) := ∀ i ∉ V, r i = 0

def GoodAt (G : Graph n) (V W A : Finset (Fin n)) (a b : Fin n) (y : Config n 4) :=
  ∃ r d, Frame G V W A y r a b ∧ Idle V r ∧ MetricJet G V W y r a b metric d

lemma multiple_point (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (f : Frame G (V.erase v) (nbr G V v) A (point p) r a b)
    {t} (m : Motion (restrict G (V.erase v)) (point p) t) (pin : Pinned A t) (nz : t a ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i ∈ V.erase v, t i = c • r i := by
  have vn : v ∉ A := fun h => (mem_erase.mp (f.sub (f.subset h))).1 rfl
  obtain ⟨c,e⟩ := one_motion s hp (q := p) (fun _ _ _ => rfl) (f.subset.trans f.sub)
    (fun _ => z_span hp (s.1.2.1.degree s.1.1))
    (fun _ => z_span hp (by rw [card_insert_of_notMem vn]; exact Nat.succ_le_succ f.large))
    f.motion f.fixed (f.sub f.left) (fun z => f.ba (by rw [z,dotProduct_zero])) _ m pin
  exact ⟨c,fun z => nz (by rw [e _ (f.sub f.left),z,zero_smul]),e⟩

lemma rational_generator (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (f : Frame G (V.erase v) (nbr G V v) A (point p) r a b)
    (jet : MetricJet G (V.erase v) (nbr G V v) (point p) r a b metric d) :
    ∃ t e, Frame G (V.erase v) (nbr G V v) A (point p) t a b ∧ Rational (Coords p) t ∧
      Idle (V.erase v) t ∧ MetricJet G (V.erase v) (nbr G V v) (point p) t a b metric e := by
  obtain ⟨l,hl⟩ := separate (Coords p) f.ba
  let T := (Coords p).val.toRingHom.toAddMonoidHom.comp l.toAddMonoidHom
  let H := V.erase v
  let t : Config n 4 := fun i => if i ∈ H then push T r i else 0
  have dot (i j) (hj : j ∈ H) : point p i ⬝ᵥ t j = T (point p i ⬝ᵥ r j) := by
    simp only [dotProduct,map_sum,t,if_pos hj,push]
    apply sum_congr rfl
    intro k _
    let x : Coords p := ⟨point p i k,rational_point p i k⟩
    change x.val * (l _).val = (l (x.val * r j k)).val
    rw [← show x • r j k = x.val * r j k from Algebra.smul_def _ _,map_smul,smul_eq_mul]
    rfl
  have idle : Idle H t := fun _ hi => if_neg hi
  have motion : Motion (restrict G H) (point p) t := by
    constructor
    · intro i
      by_cases h : i ∈ H
      · rw [dot _ _ h,f.motion.1 i,map_zero]
      rw [idle i h,dotProduct_zero]
    intro i j e
    rw [sigma,dot i j e.2.1,dot j i e.1,← map_add,← sigma,f.motion.2 _ _ e,map_zero]
  have pin : Pinned A t := by
    intro i hi
    funext k
    rw [show t i = push T r i from if_pos (show i ∈ H from f.sub (f.subset hi))]
    simp [push,f.fixed i hi]
  have nz : t a ≠ 0 := by
    intro z
    have e := dot b a (f.sub f.left)
    rw [z,dotProduct_zero] at e
    change 0 = (l _).val at e
    rw [hl] at e
    exact zero_ne_one e
  obtain ⟨c,nc,eq⟩ := multiple_point s hp f motion pin nz
  obtain ⟨g,e,k⟩ := f.multiple jet nc eq idle
  refine ⟨t,e,g,fun i j => ?_,idle,k⟩
  by_cases hi : i ∈ H
  · rw [show t i = push T r i from if_pos hi]
    exact (l (r i j)).property
  rw [idle i hi]; exact (Coords p).zero_mem

lemma generic_point (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (f : Frame G (V.erase v) (nbr G V v) A (point p) r a b)
    (jet : MetricJet G (V.erase v) (nbr G V v) (point p) r a b metric d)
    (hq : AlgebraicGeneric q) :
    GoodAt G (V.erase v) (nbr G V v) A a b (point q) := by
  obtain ⟨t,e,g,ht,idle,k⟩ := rational_generator s hp f jet
  obtain ⟨T,S,u,w,h⟩ := coordinate_maps hp hq
  rw [← h]
  exact ⟨push T t,push T e,u.push_frame (rational_point p) ht g,
    fun i hi => (u.push_zero ht i).mpr (idle _ hi),u.push_jet w (rational_point p) ht k⟩

def scaled (c : Fin n → ℝ) (x : Config n 4) : Config n 4 := fun i => c i • x i

lemma scaled_dot (c : Fin n → ℝ) (x t : Config n 4) (i j) :
    scaled c x i ⬝ᵥ scaled c t j = c i * c j * (x i ⬝ᵥ t j) := by
  rw [scaled,scaled,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma scaled_sigma (c : Fin n → ℝ) (x t : Config n 4) (i j) :
    sigma (scaled c x) (scaled c t) i j = c i * c j * sigma x t i j := by
  rw [sigma,scaled_dot,scaled_dot,sigma]; ring

lemma GoodAt.scale {c : Fin n → ℝ} (h : GoodAt G V W A a b y) (nc : ∀ i, c i ≠ 0) :
    GoodAt G V W A a b (scaled c y) := by
  obtain ⟨r,d,f,idle,jet⟩ := h
  have zero (i) : scaled c r i = 0 ↔ r i = 0 := by simp [scaled,nc i]
  have pe := scale_plane (t := scaled c r) (r := r) (a := a) (b := b) nc rfl rfl
  have pair (i j) (e : sigma y d i j + 2 * metric (r i) (r j) = 0) :
      sigma (scaled c y) (scaled c d) i j + 2 * metric (scaled c r i) (scaled c r j) = 0 := by
    rw [scaled_sigma,scaled,scaled,metric_smul]
    linear_combination c i*c j*e
  refine ⟨scaled c r,scaled c d,⟨⟨⟨fun i => by rw [scaled_dot,f.motion.1 i,mul_zero],
    fun i j e => by rw [scaled_sigma,f.motion.2 i j e,mul_zero]⟩,f.left,f.right,?_,?_,?_,?_⟩,
    f.sub,f.subset,f.large,fun i hi => (zero i).mpr (f.fixed i hi),?_⟩,
    fun i hi => (zero i).mpr (idle i hi),fun i => ?_,fun i hi j hj e => pair i j (jet.edge i hi j hj e),
    fun i hi n j hj => pair i j (jet.closed i hi (mt (zero i).mpr n) j hj),?_,?_⟩
  · rw [scaled_dot]; exact mul_ne_zero (mul_ne_zero (nc _) (nc _)) f.ab
  · rw [scaled_dot]; exact mul_ne_zero (mul_ne_zero (nc _) (nc _)) f.ba
  · exact f.large.trans (card_le_card fun i hi => mem_filter.mpr ⟨f.subset hi,(zero i).mpr (f.fixed i hi)⟩)
  · intro i hi
    rw [pe]
    exact Submodule.smul_mem _ _ (f.inside i hi)
  · intro i hi n j hj
    rw [scaled_sigma,f.closed i hi (mt (zero i).mpr n) j hj,mul_zero]
  · rw [scaled_dot,scaled,metric_smul]
    linear_combination c i*c i*jet.vertex i
  · intro i z
    rw [scaled,jet.zero i ((zero _).mp z),smul_zero]
  intro i m
  rw [pe] at m ⊢
  have z : r i ∈ plane r a b := by
    simpa [Mirror.scaled,smul_smul,nc] using Submodule.smul_mem _ (c i)⁻¹ m
  exact Submodule.smul_mem _ _ (jet.inside i z)

theorem generic_metric (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (f : Frame G (V.erase v) (nbr G V v) A (point p) r a b)
    (jet : MetricJet G (V.erase v) (nbr G V v) (point p) r a b metric d)
    (hy : AlgebraicGeneric y) :
    GoodAt G (V.erase v) (nbr G V v) A a b y := by
  obtain ⟨q,c,hq,nc,rfl⟩ := normalized_generic hy
  exact (generic_point s hp f jet hq).scale nc

end Rigidity.E3.Mirror
