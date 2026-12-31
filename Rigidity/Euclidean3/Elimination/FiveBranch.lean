module

public import Rigidity.Euclidean3.LocalRigidity.Closure

@[expose] public section

/-! Closing §5 from the five-point classification. Only the forward
direction and the missing-pair conclusion of Theorem 4 enter here. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W S : Finset (Fin n)} {v : Fin n}
  {p : Config n 3} {a : Fin n → ℝ}

lemma affine_set (five : Statement.affineFive) (hp : AlgebraicGeneric p)
    (hy : AlgebraicGeneric (homogenize p a)) (nz : ∀ i, a i ≠ 0)
    (aff : ∀ r, Motion G (homogenize p a) r → AffineOn W (homogenize p a) r)
    (big : 5 ≤ W.card) {i j} (hi : i ∈ W) (hj : j ∈ W)
    {r} (m : Motion G (homogenize p a) r) (changed : sigma (homogenize p a) r i j ≠ 0) :
    W.card = 5 ∧ ∃ D, CommonFour G univ W D := by
  let y := homogenize p a
  have classify (S : Finset (Fin n)) (ss : S ⊆ W) (sz : S.card = 5) (u : i ∈ S) (t : j ∈ S) :
      (∃ D, CommonFour G univ S D) ∧ missing G univ S = pairs S := by
    have z : AffineNontrivial {r | Motion G y r} S y := by
      constructor
      · intro q h
        obtain ⟨A,l⟩ := aff _ h
        exact ⟨A,fun x hx => l _ (ss hx)⟩
      refine ⟨r,m,?_⟩
      rintro ⟨K,sk,f⟩
      apply changed
      change sigma y r i j = 0
      rw [sigma,f _ u,f _ t]
      exact skew_pair sk _ _
    have e := five G y hy S sz
    exact ⟨(e.1.mp z).1,(e.2 z).2⟩
  have extend (x) (hx : x ∈ W) (z) (hz : z ∈ W) :
      ∃ S ⊆ W, S.card = 5 ∧ i ∈ S ∧ j ∈ S ∧ x ∈ S ∧ z ∈ S := by
    have sub : ({i,j,x,z} : Finset (Fin n)) ⊆ W :=
      insert_subset hi (insert_subset hj (insert_subset hx (singleton_subset_iff.mpr hz)))
    have le : ({i,j,x,z} : Finset (Fin n)).card ≤ 5 := by
      have h := card_insert_le i ({j,x,z} : Finset (Fin n))
      have k := card_insert_le j ({x,z} : Finset (Fin n))
      have l := card_insert_le x ({z} : Finset (Fin n))
      rw [card_singleton] at l
      omega
    obtain ⟨S,k,s,c⟩ := exists_subsuperset_card_eq sub le big
    exact ⟨S,s,c,k (by simp),k (by simp),k (by simp),k (by simp)⟩
  obtain ⟨T,tw,tn,it,jt,_,_⟩ := extend _ hi _ hj
  obtain ⟨D,dc⟩ := (classify _ tw tn it jt).1
  have dis : Disjoint D W := by
    apply disjoint_left.mpr
    intro x xd xw
    have xi : x ≠ i := fun e => (mem_sdiff.mp (dc.1 xd)).2 (e.symm ▸ it)
    obtain ⟨L,lw,ln,il,jl,xl,_⟩ := extend _ xw _ hi
    exact all_missing (classify L lw ln il jl).2 xl il xi (dc.2.2 _ xd _ it)
  have eq : W.card = 5 := by
    by_contra ne
    obtain ⟨A,fit⟩ := aff r m
    have zero (x) (h : x ∈ W ∪ D) : quadratic A (y x) = 0 := by
      have t : y x ⬝ᵥ r x = 0 := m.1 x
      rcases mem_union.mp h with l|l
      · rw [fit _ l] at t
        exact t
      have k : r x = -(Aᵀ *ᵥ y x) := opposite (r := r) hy (show 4 ≤ T.card by omega)
        (fun b g => fit b (tw g)) (fun b g =>
          (hom_closed hp nz (dc.2.2 _ l _ g).1).mp (dc.2.2 _ l _ g) _ m)
      rw [k,dotProduct_neg,neg_eq_zero,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec] at t
      exact t
    have sz : 10 ≤ (W ∪ D).card := by
      rw [card_union_of_disjoint dis.symm,dc.2.1]
      omega
    have sk := ten_skew hp nz sz zero
    apply changed
    rw [sigma,fit _ hi,fit _ hj]
    exact skew_pair sk _ _
  exact ⟨eq,(classify W (Subset.refl _) eq hi hj).1⟩

theorem constant_of_five (five : Statement.affineFive) : ConstantBranch := by
  intro n G V v s p q w c
  let W := nbr G V v
  let H := restrict G (V.erase v)
  obtain ⟨a,hy,nz⟩ := generic_scale w.1
  obtain ⟨u,f,i,hi,j,hj,ne⟩ := Star.active_pair s w.1 c
  have changed : sigma (homogenize p a) (liftVel p u a) i j ≠ 0 := by
    rw [hom_sigma]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (nz _) (nz _))) ne
  obtain ⟨sz,D,dc⟩ := affine_set five w.1 hy nz (G := H)
    (fun _ m => Star.affine_lift s w.1 c nz m) (Star.five s w.1 c)
    hi hj (lift_motion a f) changed
  have eq (d) (md : d ∈ D) (x) (mx : x ∈ W) : Closed G (V.erase v) d x :=
    closed_restrict w.1 (dc.2.2 d md x mx) (nbr_subset mx)
  exact ⟨sz,D,fun d md => mem_sdiff.mpr ⟨(eq _ md _ hi).2.1,(mem_sdiff.mp (dc.1 md)).2⟩,
    dc.2.1,eq⟩

theorem distance_of_five (five : Statement.affineFive) : DistanceBranches :=
  distance_branches (moving_branches (constant_of_five five))

end Rigidity.E3
