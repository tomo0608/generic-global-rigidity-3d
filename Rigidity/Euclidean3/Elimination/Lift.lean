module

public import Rigidity.Euclidean3.Geometry.Scale

@[expose] public section

/-! Spherical motions, ordinary velocities and the rank closure agree
under a nonzero rescaling at each vertex. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p u : Config n 3} {a : Fin n → ℝ}

def liftVel (p u : Config n 3) (a : Fin n → ℝ) : Config n 4 :=
  fun i => a i • (Fin.cons (-(p i ⬝ᵥ u i)) (u i) : Point 4)

lemma hom_inner (p u : Config n 3) (a : Fin n → ℝ) (i j : Fin n) :
    homogenize p a i ⬝ᵥ liftVel p u a j = a i * a j * ((p i - p j) ⬝ᵥ u j) := by
  change (a i • (Fin.cons 1 (p i) : Point 4)) ⬝ᵥ _ = _
  rw [liftVel,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_dotProduct]
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

lemma hom_sigma (p u : Config n 3) (a : Fin n → ℝ) (i j) :
    sigma (homogenize p a) (liftVel p u a) i j = -(a i * a j) * vel p u i j := by
  rw [sigma,hom_inner,hom_inner,← neg_sub (p i),neg_dotProduct,vel,dotProduct_sub]
  ring

lemma lift_motion (a : Fin n → ℝ) (m : FixedAt G V p u) :
    Motion (restrict G V) (homogenize p a) (liftVel p u a) := by
  refine ⟨fun i => by simp [hom_inner],fun i j e => ?_⟩
  rw [hom_sigma,m _ e.1 _ e.2.1 e.2.2,mul_zero]

lemma motion_lift (nz : ∀ i, a i ≠ 0) {r : Config n 4}
    (m : Motion (restrict G V) (homogenize p a) r) :
    ∃ u, FixedAt G V p u ∧ r = liftVel p u a := by
  let u : Config n 3 := fun i k => r i k.succ / a i
  have e : r = liftVel p u a := by
    funext i j
    have s (k : Fin 3) : a i * u i k = r i k.succ := by
      simp [u,mul_div_cancel₀ _ (nz i)]
    cases j using Fin.cases with
    | zero =>
      change r i 0 = a i * (Fin.cons (-(p i ⬝ᵥ u i)) (u i) : Point 4) 0
      rw [Fin.cons_zero,mul_neg,dotProduct,mul_sum]
      simp_rw [show ∀ k, a i * (p i k * u i k) = p i k * r i k.succ by
        intro k; rw [mul_left_comm,s]]
      have z : a i * (r i 0 + ∑ k : Fin 3, p i k * r i k.succ) = 0 := by
        rw [mul_add,mul_sum]
        simp_rw [← mul_assoc]
        simpa [dotProduct,Fin.sum_univ_succ] using m.1 i
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left (nz i))
    | succ k => simpa [liftVel] using (s k).symm
  refine ⟨u,fun i hi j hj e' => ?_,e⟩
  have h := m.2 i j ⟨hi,hj,e'⟩
  rw [e,hom_sigma] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (mul_ne_zero (nz _) (nz _)))

lemma closed_iff (hp : AlgebraicGeneric p) {i j} (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    Closed G V i j ↔ ∀ u, FixedAt G V p u → vel p u i j = 0 := by
  have inc : LinearMap.ker (rowMap (restrict (addPair G i j) V) 2 p) ≤
      LinearMap.ker (rowMap (restrict G V) 2 p) := by
    intro u m
    exact mem_row_ker.mpr fun _ l _ r a => mem_row_ker.mp m _ l _ r (Or.inl a)
  constructor
  · rintro ⟨_,_,_,e⟩ u m
    rw [rank_at_generic hp,rank_at_generic hp,rowRank,rowRank] at e
    have l := (rowMap (restrict (addPair G i j) V) 2 p).finrank_range_add_finrank_ker
    have r := (rowMap (restrict G V) 2 p).finrank_range_add_finrank_ker
    have eq := Submodule.eq_of_le_of_finrank_eq inc (by omega)
    have h := mem_row_ker.mpr m
    rw [← eq] at h
    exact mem_row_ker.mp h _ hi _ hj (Or.inr ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨ne,.inl ⟨rfl,rfl⟩⟩))
  intro h
  refine ⟨ne,hi,hj,?_⟩
  rw [rank_at_generic hp,rank_at_generic hp]
  refine le_antisymm (rank_via_ker ?_) (rank_via_ker inc)
  intro u m
  have k := mem_row_ker.mp m
  apply mem_row_ker.mpr
  rintro l hl r hr (e|e)
  · exact k _ hl _ hr e
  rcases (SimpleGraph.fromRel_adj _ _ _).mp e with ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact h _ k
  rw [vel_comm]; exact h _ k

end Rigidity.E3
