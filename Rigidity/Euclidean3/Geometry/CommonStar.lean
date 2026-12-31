module

public import Rigidity.Euclidean3.Geometry.Active

@[expose] public section

/-! For a common four-set, every incident rate vector is affine on the
neighbours. A nonradial rate vector therefore produces a constant one. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W D : Finset (Fin n)} {p u : Config n 3} {v : Fin n}

lemma CommonFour.lift (d : CommonFour G V W D) : CommonFour (restrict G V) univ W D := by
  obtain ⟨p,hp⟩ := generic_exists n
  exact ⟨Subset.trans d.1 (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)),d.2.1,
    fun i hi j hj => closed_lift hp (d.2.2 i hi j hj)⟩

lemma missing_lift (sub : W ⊆ V) (G : Graph n) :
    missing (restrict G V) univ W = missing G V W := by
  obtain ⟨p,hp⟩ := generic_exists n
  apply filter_congr
  intro e m
  exact not_congr ⟨fun h => closed_restrict hp h (sub (mem_product.mp (mem_filter.mp m).1).2),
    closed_lift hp⟩

theorem Bv.unique (b : Bv G V v) (s : OneStep G V v) :
    ∃! D, CommonFour G (V.erase v) (nbr G V v) D := by
  obtain ⟨sz,D,d⟩ := b
  refine ⟨D,d,fun E e => common_unique sz ?_ e.lift d.lift⟩
  rw [missing_lift (show nbr G V v ⊆ V.erase v from nbr_subset)]
  exact missing_star s

theorem Bv.missing_all (b : Bv G V v) (s : OneStep G V v) (jt : Source.jt44) :
    missing G (V.erase v) (nbr G V v) = pairs (nbr G V v) := by
  obtain ⟨sz,D,d⟩ := b
  obtain ⟨p,hp⟩ := (Four.dense_algebraic n 4).nonempty
  rw [← missing_lift (show nbr G V v ⊆ V.erase v from nbr_subset)]
  apply affine_missing jt (p := p) hp sz
  apply common_nontrivial hp d.lift
  rw [missing_lift (show nbr G V v ⊆ V.erase v from nbr_subset)]
  exact missing_star s

lemma affine_incident {a : Fin n → ℝ} (nz : ∀ i, a i ≠ 0)
    (fit : AffineOn W (homogenize p a) (liftVel p u a)) (v : Fin n) :
    AffineValues W p (fun i => vel p u i v) := by
  obtain ⟨A,h⟩ := fit
  let y := homogenize p a
  let r := liftVel p u a
  let z := r v + Aᵀ *ᵥ y v
  let t : Point 3 := fun k => z k.succ
  refine ⟨-(a v)⁻¹ * z 0,(-(a v)⁻¹) • t,fun i m => ?_⟩
  have e : sigma y r i v = y i ⬝ᵥ z := by
    change _ + y v ⬝ᵥ liftVel p u a i = _
    rw [h _ m,dotProduct_mulVec,← mulVec_transpose,dotProduct_comm (Aᵀ *ᵥ y v)]
    exact (dotProduct_add _ _ _).symm
  have k : -(a i * a v) * vel p u i v = a i * (z 0 + p i ⬝ᵥ t) := by
    rw [← hom_sigma]
    refine e.trans ?_
    change (a i • (Fin.cons 1 (p i) : Point 4)) ⬝ᵥ z = _
    rw [smul_dotProduct,smul_eq_mul]
    congr 1
    rw [dotProduct,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,one_mul]
    rfl
  rw [dotProduct_smul,smul_eq_mul]
  have q := nz v
  have l : -(a v) * vel p u i v = z 0 + p i ⬝ᵥ t := by
    apply mul_left_cancel₀ (nz i)
    linear_combination k
  field_simp
  linear_combination -l

theorem Bv.constant (b : Bv G V v) (s : OneStep G V v) (hp : AlgebraicGeneric p) :
    (1 : nbr G V v → ℝ) ∈ Star.space G V v p := by
  obtain ⟨_,D,d⟩ := b
  obtain ⟨a,hy,nz⟩ := generic_scale hp
  obtain ⟨u,m,no⟩ := active_star s hp
  obtain ⟨c,z,h⟩ := affine_incident nz (common_affine hy d.lift (lift_motion a m)) v
  let x := Star.incident (nbr G V v) v p u
  let t := c + p v ⬝ᵥ z
  have eq : x - Star.radial (nbr G V v) v p z = t • (1 : nbr G V v → ℝ) := by
    funext i
    change vel p u i v - (p i - p v) ⬝ᵥ z = (c + p v ⬝ᵥ z) * 1
    dsimp only at h
    rw [h i i.property,sub_dotProduct]
    ring
  have ne : t ≠ 0 := by
    intro ht
    rw [ht,zero_smul] at eq
    exact no ⟨z,(sub_eq_zero.mp eq).symm⟩
  have mem : x ∈ Star.space G V v p := ⟨⟨u,mem_row_ker.mpr m⟩,rfl⟩
  have k := Submodule.sub_mem _ mem (Star.contains hp (q := p) (fun _ _ _ => rfl) s.1.1
    (LinearMap.mem_range_self _ z))
  rw [eq] at k
  simpa [smul_smul,ne] using Submodule.smul_mem _ t⁻¹ k

end Rigidity.E3
