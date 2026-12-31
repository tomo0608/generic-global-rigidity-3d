module

public import Rigidity.Euclidean3.Stress.Quadric

@[expose] public section

/-! Conversion between rank closure, fixed pairs and their restriction
to active labels. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V S W : Finset (Fin n)} {p : Config n 3}
  {a : Fin n → ℝ} {i j : Fin n}

theorem hom_closed (hp : AlgebraicGeneric p) (nz : ∀ i, a i ≠ 0) (ne : i ≠ j) :
    Closed G univ i j ↔ FixedPair {r | Motion G (homogenize p a) r} (homogenize p a) i j := by
  rw [closed_iff hp (mem_univ _) (mem_univ _) ne]
  have eq : restrict G univ = G := by ext; simp [restrict]
  constructor
  · intro h r m
    change Motion G _ _ at m
    obtain ⟨u,f,rfl⟩ := motion_lift nz (G := G) (V := univ) (p := p) (r := r)
      (by rwa [eq])
    rw [hom_sigma,h u f,mul_zero]
  intro h u m
  have k := lift_motion a m
  rw [eq] at k
  have z := h _ k
  rw [hom_sigma] at z
  exact (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr (mul_ne_zero (nz _) (nz _)))

theorem closed_restrict (hp : AlgebraicGeneric p) (e : Closed (restrict G V) univ i j)
    (hj : j ∈ V) : Closed G V i j := by
  have h := (closed_iff hp (mem_univ _) (mem_univ _) e.1).mp e
  have k (u) (m : FixedAt G V p u) : vel p u i j = 0 :=
    h _ fun _ _ _ _ r => m _ r.1 _ r.2.1 r.2.2
  have hi : i ∈ V := by
    by_contra out
    let u : Config n 3 := fun t => if t = i then Pi.single 0 1 else 0
    have m : FixedAt G V p u := by
      intro x hx y hy _
      simp [vel,u,show x ≠ i by rintro rfl; contradiction,show y ≠ i by rintro rfl; contradiction]
    have z := k _ m
    simp [vel,u,e.1.symm] at z
    exact e.1 (congrArg Prod.fst (hp.injective (a₁ := (i,0)) (a₂ := (j,0))
      (sub_eq_zero.mp z)))
  exact (closed_iff hp hi hj e.1).mpr k

lemma closed_lift (hp : AlgebraicGeneric p) (e : Closed G V i j) :
    Closed (restrict G V) univ i j := by
  apply (closed_iff hp (mem_univ _) (mem_univ _) e.1).mpr
  intro u m
  exact (closed_iff hp e.2.1 e.2.2.1 e.1).mp e u
    (fun x a y b r => m x (mem_univ _) y (mem_univ _) ⟨a,b,r⟩)

lemma all_missing (eq : missing G univ S = pairs S) (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) : ¬ Closed G univ i j := by
  intro h
  have ordered (x y) (a : x ∈ S) (b : y ∈ S) (l : x < y) : ¬ Closed G univ x y := by
    have k : (x,y) ∈ pairs S := mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,l⟩
    rw [← eq] at k
    exact (mem_filter.mp k).2
  rcases lt_or_gt_of_ne ne with l|l
  · exact ordered _ _ hi hj l h
  obtain ⟨x,hx⟩ := generic_exists n
  refine ordered _ _ hj hi l ((closed_iff hx (mem_univ _) (mem_univ _) ne.symm).mpr ?_)
  intro u m
  rw [vel_comm]
  exact (closed_iff hx (mem_univ _) (mem_univ _) ne).mp h _ m

lemma opposite {y r : Config n 4} {M : Mat4} (hy : AlgebraicGeneric y)
    (size : 4 ≤ S.card) (fit : Fits S y r M)
    (fix : ∀ k ∈ S, sigma y r i k = 0) : r i = -(Mᵀ *ᵥ y i) := by
  apply eq_neg_of_add_eq_zero_left
  apply orthogonal_four hy size
  intro k hk
  have e := fix k hk
  rw [sigma,fit k hk,dotProduct_mulVec,← mulVec_transpose,dotProduct_comm (Mᵀ *ᵥ y i)] at e
  rw [dotProduct_add,add_comm]
  exact e

end Rigidity.E3
