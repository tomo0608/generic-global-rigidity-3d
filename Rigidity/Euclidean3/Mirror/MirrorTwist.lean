module

public import Rigidity.Euclidean3.Mirror.MirrorShear

@[expose] public section

/-! Pull back an infinitesimal variation from a sheared placement.
Both normalization and the point scales are absorbed using the
one-dimensional pinned motion space. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r d x : Config n 4}

lemma jet_of_motion (s : OneStep G V v) (hy : AlgebraicGeneric y)
    (good : GoodAt G (V.erase v) (nbr G V v) A a b y)
    (m : Motion (restrict G (V.erase v)) y x) (pin : Pinned A x)
    (idle : Idle (V.erase v) x) (nz : x a ≠ 0) :
    ∃ d, MetricJet G (V.erase v) (nbr G V v) y x a b metric d := by
  obtain ⟨r,d,f,_,jet⟩ := good
  obtain ⟨p,c,hp,nc,rfl⟩ := normalized_generic hy
  obtain ⟨t,mt,et⟩ := change_scale m nc
  obtain ⟨u,mu,eu⟩ := change_scale f.motion nc
  have vn : v ∉ A := fun h => (mem_erase.mp (f.sub (f.subset h))).1 rfl
  have pu : Pinned A u := fun i hi =>
    (smul_eq_zero.mp ((eu i).symm.trans (f.fixed i hi))).resolve_left (nc i)
  have pt : Pinned A t := fun i hi =>
    (smul_eq_zero.mp ((et i).symm.trans (pin i hi))).resolve_left (nc i)
  have un : u a ≠ 0 := fun z => f.ba (by rw [eu,z,smul_zero,dotProduct_zero])
  obtain ⟨k,hk⟩ := one_motion s hp (q := p) (fun _ _ _ => rfl) (f.subset.trans f.sub)
    (fun _ => z_span hp (s.1.2.1.degree s.1.1))
    (fun _ => z_span hp (by rw [card_insert_of_notMem vn]; exact Nat.succ_le_succ f.large))
    mu pu (f.sub f.left) un _ mt pt
  have eq (i) (hi : i ∈ V.erase v) : x i = k • r i := by
    rw [et,eu,hk _ hi,smul_comm]
  have nk : k ≠ 0 := fun z => nz (by rw [eq a (f.sub f.left),z,zero_smul])
  exact (f.multiple jet nk eq idle).2

lemma map_plane {F : Point 4 →ₗ[ℝ] Point 4} {r u : Config n 4}
    (fa : F (r a) ∈ plane u a b) (fb : F (r b) ∈ plane u a b)
    {x : Point 4} (h : x ∈ plane r a b) : F x ∈ plane u a b := by
  obtain ⟨c,k,rfl⟩ := Submodule.mem_span_pair.mp h
  rw [map_add,map_smul,map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ fa) (Submodule.smul_mem _ _ fb)

theorem twisted (s : OneStep G V v) (f : Frame G (V.erase v) (nbr G V v) A y r a b)
    (idle : Idle (V.erase v) r) (L : Form) {t : ℝ} (nt : scale L t ≠ 0)
    (hy : AlgebraicGeneric (shear L t y))
    (good : GoodAt G (V.erase v) (nbr G V v) A a b (shear L t y)) :
    ∃ d, MetricJet G (V.erase v) (nbr G V v) y r a b (twist L t) d := by
  let x := fun i => tilt L t (r i)
  have dot (i j) : shear L t y i ⬝ᵥ x j = scale L t * (y i ⬝ᵥ r j) := by
    rw [shear_dot,show x j = tilt L t (r j) from rfl,back_tilt,dotProduct_smul,smul_eq_mul]
  have motion : Motion (restrict G (V.erase v)) (shear L t y) x := by
    refine ⟨fun i => by rw [dot,f.motion.1 i,mul_zero],fun i j e => ?_⟩
    rw [sigma,dot,dot,← mul_add,← sigma,f.motion.2 _ _ e,mul_zero]
  have nz (i) (n : r i ≠ 0) : x i ≠ 0 := by
    intro z
    have h := back_tilt L t (r i)
    rw [show tilt L t (r i) = 0 from z,map_zero] at h
    exact smul_ne_zero nt n h.symm
  obtain ⟨d,k⟩ := jet_of_motion s hy good motion (fun i hi => by simp [x,f.fixed i hi])
    (fun i hi => by simp [x,idle i hi]) (nz a (fun z => f.ba (by rw [z,dotProduct_zero])))
  let e := fun i => back L t (d i)
  have pair (i j) (eq : sigma (shear L t y) d i j + 2 * metric (x i) (x j) = 0) :
      sigma y e i j + 2 * twist L t (r i) (r j) = 0 := by
    rw [sigma,shear_dot,shear_dot] at eq
    exact eq
  refine ⟨e,fun i => ?_,fun i hi j hj a => pair _ _ (k.edge i hi j hj a),
    fun i hi n j hj => pair _ _ (k.closed i hi (nz i n) j hj),fun i zi => ?_,fun i mi => ?_⟩
  · have eq := k.vertex i
    rw [shear_dot] at eq
    exact eq
  · simp only [e,k.zero i (by simp [x,zi]),map_zero]
  have m : x i ∈ plane x a b := map_plane (F := tilt L t) (u := x) (r := r)
    (show x a ∈ plane x a b from Submodule.subset_span (by simp))
    (show x b ∈ plane x a b from Submodule.subset_span (by simp)) mi
  refine map_plane (F := back L t) (u := r) (r := x) (a := a) (b := b) ?_ ?_ (k.inside i m)
  all_goals
    simp only [x,back_tilt]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end Rigidity.E3.Mirror
