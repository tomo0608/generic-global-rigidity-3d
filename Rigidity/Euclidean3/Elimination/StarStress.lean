module

public import Mathlib.Algebra.Order.Star.Real
public import Rigidity.Euclidean3.Geometry.CommonStar
public import Rigidity.Euclidean3.Stress.K55

@[expose] public section

/-! A constant incident rate annihilates the stress diagonal by virtual
work. This avoids adding the other twenty edges of a complete bipartite
graph or postulating a stress on that graph. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n} {v : Fin n}

theorem Stress.zero_diagonal (h : Stress G V p M)
    (c : (1 : nbr G V v → ℝ) ∈ Star.space G V v p) : M v v = 0 := by
  obtain ⟨⟨u,m⟩,e⟩ := c
  have a (i) (t : i ∈ nbr G V v) : vel p u i v = 1 := congrFun e ⟨i,t⟩
  let f := fun i j => if i = v then M v j else 0
  let z := fun i j : Fin n => if i = v then if j = v then 2 * M v v else 0 else 0
  have term (i j) : M i j * vel p u i j = f i j + f j i - z i j := by
    by_cases iv : i = v
    · subst i
      by_cases jv : j = v
      · subst j; simp [f,z,vel]; ring
      simp only [f,z,if_pos rfl,if_neg jv,add_zero,sub_zero]
      by_cases nz : M v j = 0
      · simp [nz]
      obtain ⟨_,mj,t⟩ := h.support _ _ nz
      rw [vel_comm,a j (mem_filter.mpr ⟨mj,t.resolve_left (Ne.symm jv)⟩),mul_one]
    by_cases jv : j = v
    · subst j
      simp only [f,z,if_pos rfl,if_neg iv,zero_add,sub_zero]
      rw [h.symm.apply v i]
      by_cases nz : M v i = 0
      · simp [nz]
      obtain ⟨_,mi,t⟩ := h.support _ _ nz
      rw [a i (mem_filter.mpr ⟨mi,t.resolve_left (Ne.symm iv)⟩),mul_one]
    simp only [f,z,if_neg iv,if_neg jv,zero_add,sub_zero]
    by_cases nz : M i j = 0
    · simp [nz]
    obtain ⟨mi,mj,rfl|t⟩ := h.support _ _ nz
    · simp [vel]
    rw [mem_row_ker.mp m i (mem_erase.mpr ⟨iv,mi⟩) j (mem_erase.mpr ⟨jv,mj⟩) t,mul_zero]
  have k := h.virtual_work u
  simp_rw [term,sum_sub_distrib,sum_add_distrib] at k
  have b : ∑ i, ∑ j, f i j = 0 := by
    have t : ∑ j, M v j = 0 := by simpa [mulVec,dotProduct] using congrFun h.constant v
    simp [f,sum_ite_irrel,t]
  rw [sum_comm (f := fun i j => f j i),b] at k
  simp [z,sum_ite_irrel] at k
  exact k

theorem Bv.not_global (cgt : Source.cgt210) (b : Bv G V v) (s : OneStep G V v) :
    ¬ GGR G V := by
  intro hg
  have size := s.1.2.1.1
  obtain ⟨p,hp,M,h,pos,r⟩ := generic_psd cgt size hg
  have diag := h.zero_diagonal (b.constant s hp)
  have z := (pos.dotProduct_mulVec_zero_iff (x := Pi.single v 1)).mp
    (by rw [mulVec_single_one]; simp [diag])
  have aff : AffineValues V p (Pi.single v 1) :=
    affine_range.mp (by rw [← h.kernel_eq hp (by omega) r]; exact LinearMap.mem_ker.mpr z)
  have sz : 4 ≤ (V.erase v).card := by rw [card_erase_of_mem s.1.1]; omega
  have e := affine_vanish hp (erase_subset _ _) sz aff
    (fun j hj => by simp [Pi.single_apply,(mem_erase.mp hj).1]) v s.1.1
  simp at e

theorem dichotomy_from_five (cgt : Source.cgt210) (jt : Source.jt44) (five : FiveForward) :
    Statement.dichotomy :=
  dichotomy_of_branches (distance_of_five (affine_five jt five)) (fun _ _ _ s b =>
    ⟨b.missing_all s jt,b.not_global cgt s⟩)

theorem elimination_from_five (jt : Source.jt44) (five : FiveForward)
    (collapse : Statement.collapse) (mirror : Statement.mirrorExclusion) :
    Statement.elimination :=
  peel_of_branches k55 (distance_of_five (affine_five jt five)) collapse mirror

end Rigidity.E3
