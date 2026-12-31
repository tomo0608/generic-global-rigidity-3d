module

public import Rigidity.Euclidean3.Geometry.RateSpace

@[expose] public section

/-! The common four-dimensional space of incident edge rates contains
the three radial columns of each realization, hence every difference row. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Star
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3} {v : Fin n}

def radial (W : Finset (Fin n)) (v : Fin n) (p : Config n 3) :
    Point 3 →ₗ[ℝ] (W → ℝ) where
  toFun z i := (p i - p v) ⬝ᵥ z
  map_add' := by intros; ext; simp [dotProduct_add]
  map_smul' := by intros; ext; simp [dotProduct_smul]

def incident (W : Finset (Fin n)) (v : Fin n) (p : Config n 3) :
    Config n 3 →ₗ[ℝ] (W → ℝ) where
  toFun u i := vel p u i v
  map_add' := by intros; ext; simp [vel,dotProduct_add]; ring
  map_smul' := by intros; ext; simp [vel,dotProduct_smul,mul_sub]

def space (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (p : Config n 3) :=
  LinearMap.range ((incident (nbr G V v) v p).comp
    (LinearMap.ker (rowMap (restrict G (V.erase v)) 2 p)).subtype)

lemma small (s : OneStep G V v) (hp : AlgebraicGeneric p) :
    Module.finrank ℝ (space G V v p) ≤ 4 := by
  let f := rowMap (restrict G (V.erase v)) 2 p
  let g := incident (nbr G V v) v p
  let h := rowMap (restrict G V) 2 p
  have inc : LinearMap.ker h ≤ LinearMap.ker f := fun _ m =>
    mem_row_ker.mpr fun _ i _ j a =>
      mem_row_ker.mp m _ (mem_erase.mp i).2 _ (mem_erase.mp j).2 a
  have zero : LinearMap.ker h ≤ LinearMap.ker g := by
    intro u m
    rw [LinearMap.mem_ker]
    exact funext fun i => mem_row_ker.mp m _ (mem_filter.mp i.property).1 _ s.1.1
      (mem_filter.mp i.property).2.symm
  have b := relative_bound f g h inc zero
  have k : Module.finrank ℝ (space G V v p) + rank G (V.erase v) ≤ rank G V := by
    rw [rank_at_generic hp,rank_at_generic hp]
    exact b
  have one := s.2
  rw [freedom,card_erase_of_mem s.1.1] at one
  rw [s.1.2.2.1.1.2] at k
  omega

lemma contains (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (hv : v ∈ V) :
    LinearMap.range (radial (nbr G V v) v q) ≤ space G V v p := by
  rintro _ ⟨z,rfl⟩
  let b : Config n 3 := fun i => if i = v then -z else 0
  have m : rowMap (restrict G V) 2 q b ∈ LinearMap.range (rowMap (restrict G V) 2 p) := by
    rw [differential_image hp he]
    exact ⟨b,rfl⟩
  obtain ⟨u,eq⟩ := m
  have same (i j) (a : (restrict G V).Adj i j) : vel p u i j = vel q b i j := by
    have aux (x y) (h : (restrict G V).Adj x y) (lt : x < y) : vel p u x y = vel q b x y := by
      let e : Edge (restrict G V) := ⟨(x,y),lt,h⟩
      exact (eval_row e p u).symm.trans ((congrFun eq e).trans (eval_row e q b))
    rcases lt_or_gt_of_ne a.ne with l|l
    · exact aux _ _ a l
    rw [vel_comm,vel_comm q]
    exact aux _ _ a.symm l
  have fixed : FixedAt G (V.erase v) p u := by
    intro i hi j hj adj
    rw [same _ _ ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,adj⟩]
    simp [vel,b,(mem_erase.mp hi).1,(mem_erase.mp hj).1]
  refine ⟨⟨u,mem_row_ker.mpr fixed⟩,?_⟩
  funext i
  obtain ⟨m,a⟩ := mem_filter.mp i.property
  change vel p u i v = (q i - q v) ⬝ᵥ z
  rw [same _ _ ⟨m,hv,a.symm⟩]
  simp [vel,b,a.ne.symm]

lemma dim (s : Step G V v) (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q) :
    Module.finrank ℝ (LinearMap.range (radial (nbr G V v) v q)) = 3 := by
  have inj : Function.Injective (radial (nbr G V v) v q) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z m
    exact radial_span hp he s.2.2.1.1 s.2.1.1 s.1 z (fun i hi => congrFun m ⟨i,hi⟩)
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Point]

def delta (p q : Config n 3) (W : Finset (Fin n)) (j : W) : W → ℝ :=
  fun i => sq (q i) (q j) - sq (p i) (p j)

lemma delta_formula (w : Witness G V v p q) (hv : v ∈ V) (j : nbr G V v) :
    delta p q (nbr G V v) j =
    (2:ℝ) • (radial (nbr G V v) v p (p j - p v) - radial (nbr G V v) v q (q j - q v)) := by
  have d (i : nbr G V v) : sq (p i) (p v) = sq (q i) (q v) :=
    w.2.1 _ _ ⟨(mem_filter.mp i.property).1,hv,(mem_filter.mp i.property).2.symm⟩
  funext i
  simp only [delta,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,radial,LinearMap.coe_mk,AddHom.coe_mk]
  rw [gram_sq _ _ (q v),gram_sq (p i) _ (p v),d i,d j]
  ring

lemma delta_mem (w : Witness G V v p q) (hv : v ∈ V) (j : nbr G V v) :
    delta p q (nbr G V v) j ∈ space G V v p := by
  rw [delta_formula w hv]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (contains w.1 (q := p) (fun _ _ _ => rfl) hv (LinearMap.mem_range_self _ _))
    (contains w.1 w.2.1 hv (LinearMap.mem_range_self _ _)))

end Rigidity.E3.Star
