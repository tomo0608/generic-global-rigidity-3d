module

public import Rigidity.Euclidean3.Geometry.Transfer
public import Rigidity.Euclidean3.Stress.Kernel

@[expose] public section

/-! Shared-kernel sufficiency without a separate conic-at-infinity theorem.
Each row of the difference of the two squared-distance matrices belongs
to the shared kernel. It vanishes at the vertex and all its neighbours. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {x : Fin n → ℝ} {i : Fin n}

theorem affine_vanish (hp : AlgebraicGeneric p) (sub : W ⊆ V) (size : 4 ≤ W.card)
    (aff : AffineValues V p x) (zero : ∀ j ∈ W, x j = 0) : ∀ j ∈ V, x j = 0 := by
  obtain ⟨c,u,eq⟩ := aff
  have h := full_span hp size u (-c) (fun j hj => by linarith [eq j (sub hj),zero j hj])
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < W.card by omega)
  have z := eq a (sub ha)
  rw [zero a ha,h,dotProduct_zero,add_zero] at z
  intro j hj
  rw [eq j hj,h,dotProduct_zero,add_zero,z.symm]

theorem affine_interpolate (hp : AlgebraicGeneric p) (size : W.card = 4) (x : Fin n → ℝ) :
    AffineValues W p x := by
  have dim : Module.finrank ℝ (AffParams W) = Module.finrank ℝ (Fin n → ℝ) := by
    have le := card_le_univ W
    rw [Fintype.card_fin] at le
    simp only [AffParams,Point,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
      Fintype.card_fin,Fintype.card_coe,card_compl]
    omega
  exact affine_range.mp ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    (affine_inj hp size.ge) x)

lemma Stress.small_row (s : Stress G V p M) (hp : AlgebraicGeneric p) (size : 5 ≤ V.card)
    (hi : i ∈ V) (low : (nbr G V i).card ≤ 3) : ∀ j, M i j = 0 := by
  have sub : insert i (nbr G V i) ⊆ V := insert_subset hi (filter_subset _ _)
  obtain ⟨W,sw,_,sz⟩ := exists_subsuperset_card_eq sub
    (show (insert i (nbr G V i)).card ≤ 4 by have := card_insert_le i (nbr G V i); omega)
    (show 4 ≤ V.card by omega)
  intro j
  obtain ⟨c,u,h⟩ := affine_interpolate hp sz (Pi.single j 1)
  let y : Fin n → ℝ := fun k => c + p k ⬝ᵥ u
  have aff : AffineValues V p y := ⟨c,u,fun _ _ => rfl⟩
  have e : (M *ᵥ Pi.single j 1) i = (M *ᵥ y) i := by
    simp only [mulVec,dotProduct]
    apply sum_congr rfl
    intro k _
    by_cases z : M i k = 0
    · simp [z]
    obtain ⟨_,mem,rfl | adj⟩ := s.support i k z
    · rw [h _ (sw (mem_insert_self _ _))]
    rw [h _ (sw (mem_insert_of_mem (mem_filter.mpr ⟨mem,adj⟩)))]
  rw [mulVec_single_one,aff.shared M s] at e
  exact e

def MinimalShared (G : Graph n) (V : Finset (Fin n)) (p : Config n 3) : Prop :=
  ∀ x, SharedKernel G V p x → AffineValues V p x

theorem MinimalShared.degree (h : MinimalShared G V p) (hp : AlgebraicGeneric p)
    (size : 5 ≤ V.card) (hi : i ∈ V) : 4 ≤ (nbr G V i).card := by
  by_contra! low
  have sh : SharedKernel G V p (Pi.single i 1) := by
    intro M s
    rw [mulVec_single_one]
    funext j
    exact (s.symm.apply _ _).trans (s.small_row hp size hi (by omega) j)
  have sz : 4 ≤ (V.erase i).card := by rw [card_erase_of_mem hi]; omega
  have z := affine_vanish hp (erase_subset i V) sz (h _ sh)
    (fun j hj => by simp [Pi.single_apply,(mem_erase.mp hj).1]) i hi
  simp at z

lemma Stress.distance_moment (s : Stress G V p M) (a b : Point 3) (i : Fin n) :
    ∑ j, M i j * sq a (p j) = ∑ j, M i j * sq b (p j) := by
  have c : ∑ j, M i j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant i
  have pc (k) : ∑ j, M i j * p j k = 0 := congrFun (s.coordinate k) i
  apply sub_eq_zero.mp
  simp only [sq,measure_sq,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp_rw [show ∀ j, M i j * (a k - p j k)^2 - M i j * (b k - p j k)^2 =
    (a k ^ 2 - b k ^ 2) * M i j - (2 * (a k - b k)) * (M i j * p j k) by intros; ring]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,c,pc]
  ring

theorem distance_row_shared (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (a : Fin n) : SharedKernel G V p (fun j => sq (p a) (p j) - sq (q a) (q j)) := by
  intro M s
  funext i
  change (∑ j, M i j * (sq (p a) (p j) - sq (q a) (q j))) = 0
  simp only [mul_sub,sum_sub_distrib]
  rw [s.distance_moment _ (p i),(s.transfer hp he).distance_moment _ (q i)]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro j _
  by_cases z : M i j = 0
  · simp [z]
  obtain ⟨hi,hj,rfl | adj⟩ := s.support i j z
  · simp only [sq_zero]
  exact congrArg (M i j * ·) (he i j ⟨hi,hj,adj⟩)

theorem MinimalShared.unique (h : MinimalShared G V p) (hp : AlgebraicGeneric p)
    (size : 5 ≤ V.card) (he : Equivalent (restrict G V) 2 p q) :
    ∀ i ∈ V, ∀ j ∈ V, sq (p i) (p j) = sq (q i) (q j) := by
  intro i hi j hj
  exact sub_eq_zero.mp (affine_vanish hp (filter_subset (G.Adj i) V) (h.degree hp size hi)
    (h _ (distance_row_shared hp he i)) (fun k hk => sub_eq_zero.mpr
      (he i k ⟨hi,(mem_filter.mp hk).1,(mem_filter.mp hk).2⟩)) j hj)

theorem MaxStress.unique (h : MaxStress G V p) (hp : AlgebraicGeneric p)
    (size : 5 ≤ V.card) (he : Equivalent (restrict G V) 2 p q) :
    ∀ i ∈ V, ∀ j ∈ V, sq (p i) (p j) = sq (q i) (q j) :=
  MinimalShared.unique (fun _ => (h.shared_iff hp (by omega)).mp) hp size he

theorem shared_all_sufficient (size : 5 ≤ V.card)
    (h : ∀ p, AlgebraicGeneric p → MinimalShared G V p) : GGR G V :=
  fun p hp _ he => (h p hp).unique hp size he

end Rigidity.E3
