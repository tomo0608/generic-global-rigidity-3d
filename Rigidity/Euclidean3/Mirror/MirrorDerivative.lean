module

public import Rigidity.Euclidean3.Mirror.Mirror
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.Bad

@[expose] public section

/-! Lemma 16. Differentiate the uniquely normalized homogeneous motion
as a function of all homogeneous coordinates. Polarization gives the
direction for every real symmetric matrix. -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.Mirror

section System
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The unique solution on the regular locus. -/
def solution (f : E → E →L[ℝ] F) (e : F) (x : E) : E :=
  if h : ∃ r, f x r = e then h.choose else 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma solves {f : E → E →L[ℝ] F} {e : F} {x : E}
    (h : ∃ r, f x r = e) : f x (solution f e x) = e := by
  rw [solution,dif_pos h]
  exact h.choose_spec

/-- For an overdetermined affine family, a fixed left inverse at the
base point gives a square invertible system locally. Consistency on a
dense set implies consistency throughout this neighborhood. -/
private theorem solve_derivative (T : E →L[ℝ] E →L[ℝ] F) (P : E →L[ℝ] F)
    (e : F) (x : E) (inj : Function.Injective (T x + P))
    (dens : Dense {z | ∃ r, (T z + P) r = e}) :
    let g := solution (fun z => T z + P) e
    DifferentiableAt ℝ g x ∧
      ∀ t, (T x + P) (fderiv ℝ g x t) + T t (g x) = 0 := by
  let f := fun z => T z + P
  let g := solution f e
  obtain ⟨C,hC⟩ := (f x).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let L := C.toContinuousLinearMap
  let H := fun z => L.comp (f z)
  have one : H x = 1 := by
    ext u
    exact LinearMap.congr_fun hC u
  have diff (z) : DifferentiableAt ℝ H z :=
    (differentiableAt_const L).clm_comp ((T.hasFDerivAt.add_const P).differentiableAt)
  have units (z) (hz : IsUnit (H z)) : ∀ᶠ w in 𝓝 z, IsUnit (H w) :=
    (diff z).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hz)
  let u := fun z => Ring.inverse (H z) (L e)
  have du (z) (hz : IsUnit (H z)) : DifferentiableAt ℝ u z :=
    ((differentiableAt_inverse hz).comp z (diff z)).clm_apply (differentiableAt_const _)
  have uniq (z) (hz : IsUnit (H z)) (r) (hr : f z r = e) : r = u z := by
    change r = Ring.inverse (H z) (L e)
    rw [← hr]
    change r = (Ring.inverse (H z) * H z) r
    rw [Ring.inverse_mul_cancel _ hz]
    rfl
  have valid (z) (hz : IsUnit (H z)) : f z (u z) = e := by
    by_contra bad
    have a : ContinuousAt (fun w => f w (u w)) z :=
      (((T.hasFDerivAt.add_const P).differentiableAt).clm_apply (du z hz)).continuousAt
    have ev := (units z hz).and (a.eventually_ne bad)
    obtain ⟨w,⟨r,hr⟩,hw⟩ := dens.exists_mem_open isOpen_interior ⟨z,mem_interior_iff_mem_nhds.mpr ev⟩
    obtain ⟨hu,ne⟩ := interior_subset hw
    exact ne ((congrArg (f w) (uniq w hu r hr).symm).trans hr)
  have unit : IsUnit (H x) := one.symm ▸ isUnit_one
  have eq : ∀ᶠ z in 𝓝 x, f z (g z) = e := (units x unit).mono fun z hz =>
    solves (f := f) ⟨_,valid z hz⟩
  have dg : DifferentiableAt ℝ g x := (du x unit).congr_of_eventuallyEq
    ((eq.and (units x unit)).mono fun z hz => uniq z hz.2 _ hz.1)
  refine ⟨dg,fun t => ?_⟩
  have D := (T.hasFDerivAt.add_const P).clm_apply dg.hasFDerivAt
  have z := D.unique ((hasFDerivAt_const e x).congr_of_eventuallyEq eq)
  exact DFunLike.congr_fun z t

end System


variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
    {y r t : Config n 4} {p q : Config n 3}

abbrev Rows (n : ℕ) :=
  (Fin n → ℝ) × (Fin n → Fin n → ℝ) × ℝ × Config n 4

def moving (G : Graph n) (V : Finset (Fin n)) (a b : Fin n)
    (y : Config n 4) : Config n 4 →ₗ[ℝ] Rows n where
  toFun r := (fun i => y i ⬝ᵥ r i, fun i j => if (restrict G V).Adj i j then sigma y r i j else 0,
    y b ⬝ᵥ r a, 0)
  map_add' r t := by
    ext <;> simp [dotProduct_add,sigma,ite_add_ite,add_add_add_comm]
  map_smul' c r := by
    ext <;> simp [dotProduct_smul,sigma,mul_add]

def coeff (G : Graph n) (V : Finset (Fin n)) (a b : Fin n) :
    Config n 4 →L[ℝ] Config n 4 →L[ℝ] Rows n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => (moving G V a b y).toContinuousLinearMap
    map_add' := by
      intro y z
      ext <;> simp [moving,add_dotProduct,sigma,ite_add_ite,add_add_add_comm]
    map_smul' := by
      intro c y
      ext <;> simp [moving,smul_dotProduct,sigma,mul_add] }

def pins (V A : Finset (Fin n)) : Config n 4 →L[ℝ] Rows n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun r => (0,0,0,fun i => if i ∈ A ∨ i ∉ V then r i else 0)
    map_add' := by intro r t; ext <;> simp; split <;> simp_all
    map_smul' := by intro c r; ext <;> simp; split <;> simp_all }

def rhs (n : ℕ) (c : ℝ) : Rows n := (0,0,c,0)

/-- The homogeneous motion pinned on A, extended by zero off V and
normalized by the evaluation at b of its velocity at a. -/
def generator (G : Graph n) (V A : Finset (Fin n)) (a b : Fin n) : Config n 4 → Config n 4 :=
  solution (fun z => coeff G V a b z + pins V A) (rhs n 1)

def Normalized (G : Graph n) (V A : Finset (Fin n)) (a b : Fin n)
    (y r : Config n 4) : Prop :=
  Motion (restrict G V) y r ∧ Pinned A r ∧ Idle V r ∧ y b ⬝ᵥ r a = 1

private lemma system_iff {c : ℝ} :
    (coeff G V a b y + pins V A) r = rhs n c ↔
      Motion (restrict G V) y r ∧ Pinned A r ∧ Idle V r ∧ y b ⬝ᵥ r a = c := by
  change ((fun i => y i ⬝ᵥ r i), (fun i j => if (restrict G V).Adj i j then sigma y r i j else 0),
    y b ⬝ᵥ r a, (0 : Config n 4)) + ((0,0,0,fun i => if i ∈ A ∨ i ∉ V then r i else 0) : Rows n)
    = rhs n c ↔ _
  simp only [rhs,Prod.mk_add_mk,add_zero,zero_add,Prod.mk.injEq,Motion,VertexMotion,Pinned,Idle]
  constructor
  · rintro ⟨u,e,m,k⟩
    have pin (i) (hi : i ∈ A ∨ i ∉ V) : r i = 0 := by simpa [hi] using congrFun k i
    exact ⟨⟨fun i => congrFun u i,fun i j h => by simpa [h] using congrFun (congrFun e i) j⟩,
      fun i hi => pin i (.inl hi),fun i hi => pin i (.inr hi),m⟩
  rintro ⟨⟨h,k⟩,p,d,m⟩
  refine ⟨funext h,funext fun i => funext fun j => ?_,m,funext fun i => ?_⟩
  · split
    · exact k _ _ ‹_›
    rfl
  split
  · next hi => exact hi.elim (p i) (d i)
  rfl


private lemma GoodAt.normal (h : GoodAt G V W A a b y) :
    ∃ r, Normalized G V A a b y r ∧ Frame G V W A y r a b ∧
      ∃ d, MetricJet G V W y r a b metric d := by
  obtain ⟨r,d,f,idle,k⟩ := h
  let c := (y b ⬝ᵥ r a)⁻¹
  have idle' : Idle V (c • r) := fun i hi => by simp [idle i hi]
  obtain ⟨g,l⟩ := f.multiple k (inv_ne_zero f.ba) (fun i _ => rfl) idle'
  refine ⟨c • r,⟨g.motion,g.fixed,idle',?_⟩,g,l⟩
  simp only [Pi.smul_apply,dotProduct_smul,smul_eq_mul,c,inv_mul_cancel₀ f.ba]

private lemma system_injective (s : OneStep G V v) (hy : AlgebraicGeneric y)
    (f : Frame G (V.erase v) (nbr G V v) A y r a b) :
    Function.Injective (coeff G (V.erase v) a b y + pins (V.erase v) A) := by
  apply (LinearMap.ker_eq_bot (f := (coeff G (V.erase v) a b y + pins (V.erase v) A).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨mt,pt,idle,z⟩ := (system_iff (G := G) (V := V.erase v) (A := A)
    (a := a) (b := b) (y := y) (r := x) (c := 0)).mp hx
  obtain ⟨p,c,hp,nc,rfl⟩ := normalized_generic hy
  obtain ⟨t,m,et⟩ := change_scale mt nc
  obtain ⟨u,mu,eu⟩ := change_scale f.motion nc
  have vn : v ∉ A := fun h => (mem_erase.mp (f.sub (f.subset h))).1 rfl
  have pu : Pinned A u := fun i hi =>
    (smul_eq_zero.mp ((eu i).symm.trans (f.fixed i hi))).resolve_left (nc i)
  have pin : Pinned A t := fun i hi =>
    (smul_eq_zero.mp ((et i).symm.trans (pt i hi))).resolve_left (nc i)
  have un : u a ≠ 0 := fun h => f.ba (by rw [eu,h,smul_zero,dotProduct_zero])
  obtain ⟨k,hk⟩ := one_motion s hp (q := p) (fun _ _ _ => rfl) (f.subset.trans f.sub)
    (fun _ => z_span hp (s.1.2.1.degree s.1.1))
    (fun _ => z_span hp (by rw [card_insert_of_notMem vn]; exact Nat.succ_le_succ f.large))
    mu pu (f.sub f.left) un _ m pin
  have eq (i) (hi : i ∈ V.erase v) : x i = k • r i := by
    rw [et,eu,hk _ hi,smul_comm]
  rw [eq _ (f.sub f.left),dotProduct_smul,smul_eq_mul] at z
  have zero := (mul_eq_zero.mp z).resolve_right f.ba
  funext i
  by_cases hi : i ∈ V.erase v
  · rw [eq _ hi,zero,zero_smul]; rfl
  exact idle i hi

/-- A rank-one displacement of the points is the action of the
symmetric matrix representing the square of a linear form. -/
def displacement (r : Config n 4) (l : Form) : Config n 4 := fun i => l (r i) • dual l

private lemma variation_eq (f : Frame G V W A y r a b) (idle : Idle V r)
    {l : Form} {d : Config n 4}
    (m : Variation G V y r (plane r a b) l d)
    (norm : y b ⬝ᵥ d a + l (r b) * l (r a) = 0) :
    ∃ e, (coeff G V a b y + pins V A) e + coeff G V a b (displacement r l) r = 0 ∧
      ∀ i ∈ W, e i ∈ plane r a b := by
  let e : Config n 4 := fun i => if i ∈ V then d i else 0
  have edge (i j) (h : (restrict G V).Adj i j) :
      sigma y e i j + sigma (displacement r l) r i j = 0 := by
    simp only [sigma,displacement,smul_dotProduct,dual_apply,smul_eq_mul,e,if_pos h.1,if_pos h.2.1]
    have g := m.edge i h.1 j h.2.1 h.2.2
    unfold sigma at g
    linear_combination g
  refine ⟨e,?_,fun i hi => by
    rw [show e i = d i from if_pos (f.sub hi)]
    exact m.plane i (f.sub hi) (f.inside i hi)⟩
  rw [show (coeff G V a b y + pins V A) e = coeff G V a b y e + pins V A e from rfl]
  simp only [coeff,pins,moving,LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_add_mk,add_zero,zero_add,Prod.mk.injEq,Prod.mk_eq_zero]
  exact ⟨funext fun i => by
    by_cases hi : i ∈ V
    · simpa [e,hi,displacement,smul_dotProduct,dual_apply] using m.vertex i
    simp [e,hi,displacement,smul_dotProduct,dual_apply,idle i hi],
    funext fun i => funext fun j => by
      by_cases h : (restrict G V).Adj i j
      · simpa [h] using edge i j h
      simp [h],by simpa [e,f.sub f.left,displacement,smul_dotProduct,dual_apply] using norm,
    funext fun i => by
      by_cases hi : i ∈ V
      · by_cases ha : i ∈ A
        · simp [ha,e,hi,m.zero i hi (f.fixed i ha)]
        simp [ha,hi]
      simp [hi,e]⟩


private lemma rankOne_derivative (s : OneStep G V v)
    (h : ∀ z, AlgebraicGeneric z → GoodAt G (V.erase v) (nbr G V v) A a b z)
    (hy : AlgebraicGeneric y) :
    let g := generator G (V.erase v) A a b
    Normalized G (V.erase v) A a b y (g y) ∧
    (∀ x, Normalized G (V.erase v) A a b y x → x = g y) ∧
    Frame G (V.erase v) (nbr G V v) A y (g y) a b ∧ DifferentiableAt ℝ g y ∧
    ∀ l, ∀ i ∈ nbr G V v, fderiv ℝ g y (displacement (g y) l) i ∈ plane (g y) a b := by
  let g := generator G (V.erase v) A a b
  let f := fun z => coeff G (V.erase v) a b z + pins (V.erase v) A
  obtain ⟨r,norm,frame,d,k⟩ := (h _ hy).normal
  have inj := system_injective s hy frame
  have dens : Dense {z | ∃ x, f z x = rhs n 1} := by
    apply (Four.dense_algebraic n 4).mono
    intro z hz
    obtain ⟨x,hx,_⟩ := (h _ hz).normal
    exact ⟨x,system_iff.mpr hx⟩
  have ng : f y (g y) = rhs n 1 := solves (f := f) ⟨r,system_iff.mpr norm⟩
  have unique (x) (hx : Normalized G (V.erase v) A a b y x) : x = g y :=
    inj ((system_iff.mpr hx).trans ng.symm)
  have eq : r = g y := unique _ norm
  subst r
  obtain ⟨dg,D⟩ := solve_derivative (coeff G (V.erase v) a b) (pins (V.erase v) A)
    (rhs n 1) y inj dens
  refine ⟨norm,unique,frame,dg,fun l i hi => ?_⟩
  obtain ⟨t,nt,n₁,n₂,h₁,h₂⟩ := line_generic hy l
  obtain ⟨x,hx⟩ := twisted s frame norm.2.2.1 l n₁ h₁ (h _ h₁)
  obtain ⟨w,hw⟩ := twisted s frame norm.2.2.1 l n₂ h₂ (h _ h₂)
  obtain ⟨u,hu⟩ := rank_one nt hx hw k
  obtain ⟨e,m,nr,_⟩ := normalize frame hu
  obtain ⟨j,hj,inside⟩ := variation_eq frame norm.2.2.1 m nr
  have de : fderiv ℝ g y (displacement (g y) l) = j :=
    inj (add_right_cancel ((D (displacement (g y) l)).trans hj.symm))
  rw [show fderiv ℝ (generator G (V.erase v) A a b) y
    (displacement (generator G (V.erase v) A a b y) l) = j from de]
  exact inside i hi


/-- A symmetric displacement is a linear combination of rank-one
displacements, using the coordinate rows of B and polarization. -/
private lemma symmetric_displacement (r : Config n 4) (B : Mat4) (sym : B.IsSymm) :
    let l : Fin 4 → Form := fun i => LinearMap.proj i
    let k : Fin 4 → Form := fun i => (l i).comp B.mulVecLin
    (2 : ℝ) • (fun i => B *ᵥ r i) =
      ∑ i, (displacement r (l i + k i) - displacement r (l i) - displacement r (k i)) := by
  intro l k
  funext v j
  have term (i) : (displacement r (l i + k i) - displacement r (l i) -
      displacement r (k i)) v j =
      B j i * r v i + (if i = j then (B *ᵥ r v) i else 0) := by
    simp only [displacement,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,dual,LinearMap.add_apply,l,k,
      LinearMap.comp_apply,LinearMap.proj_apply,mulVecLin_apply,mulVec_single_one,transpose_apply,
      Matrix.col_apply,sym.apply j i,Pi.single_apply]
    split <;> ring
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,term,sum_add_distrib]
  rw [sum_ite_eq' _ j,if_pos (mem_univ j)]
  change 2 * (B *ᵥ r v) j = (B *ᵥ r v) j + (B *ᵥ r v) j
  ring

private lemma symmetric_derivative {U : Submodule ℝ (Point 4)} {i : Fin n}
    (D : Config n 4 →L[ℝ] Config n 4)
    (h : ∀ l, D (displacement r l) i ∈ U)
    (B : Mat4) (sym : B.IsSymm) : D (fun j => B *ᵥ r j) i ∈ U := by
  apply (U.smul_mem_iff (show (2 : ℝ) ≠ 0 by norm_num)).mp
  rw [← Pi.smul_apply,← map_smul,symmetric_displacement r B sym,map_sum,Finset.sum_apply]
  apply U.sum_mem
  intro j _
  simp only [map_sub,Pi.sub_apply]
  exact U.sub_mem (U.sub_mem (h _) (h _)) (h _)

/-- Lemma 16, equation (7). The normalized motion is unique and
differentiable. For every symmetric B its derivative along y' = Br
is in the original plane at both anchors and at every point of W. -/
theorem Aligned.stationary_derivative (h : Aligned G V v p q L A a) (s : OneStep G V v)
    (hb : b ∈ L) (ne : a ≠ b) (hy : AlgebraicGeneric y) :
    let g := generator G (V.erase v) A a b
    let r := g y
    Normalized G (V.erase v) A a b y r ∧
      (∀ x, Normalized G (V.erase v) A a b y x → x = r) ∧
      DifferentiableAt ℝ g y ∧
      ∀ B : Mat4, B.IsSymm →
        let d := fderiv ℝ g y (fun i => B *ᵥ r i)
        HasDerivAt (fun t : ℝ => g (y + t • (fun i => B *ᵥ r i))) d 0 ∧
        d a ∈ plane r a b ∧ d b ∈ plane r a b ∧
        ∀ i ∈ nbr G V v, d i ∈ plane r a b := by
  obtain ⟨D,E,m⟩ := h.directions s
  have f := h.frame m Bad.jt44 s hb ne
  have k := h.metric_jet m Bad.jt44 s hb ne
  obtain ⟨norm,unique,frame,diff,vary⟩ := rankOne_derivative s
    (fun _ hz => generic_metric s h.witness.1 f k hz) hy
  intro g r
  refine ⟨norm,unique,diff,fun B sym => ?_⟩
  let t : Config n 4 := fun i => B *ᵥ r i
  have within (i) (hi : i ∈ nbr G V v) : fderiv ℝ g y t i ∈ plane r a b :=
    symmetric_derivative (fderiv ℝ g y) (fun l => vary l i hi) B sym
  have line : HasDerivAt (fun c : ℝ => y + c • t) t 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const t).const_add y
  refine ⟨?_,within _ frame.left,within _ frame.right,within⟩
  have dg : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • t) := by
    simpa using diff.hasFDerivAt
  exact dg.comp_hasDerivAt 0 line

end Rigidity.E3.Mirror
