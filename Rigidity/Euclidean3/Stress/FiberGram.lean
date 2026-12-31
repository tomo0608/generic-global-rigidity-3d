module

public import Rigidity.Euclidean3.Stress.FiberSlice
public import Rigidity.Euclidean3.Covers.Crossing

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


lemma quadratic (x y : Point 3) : measureP 2 x y = x ⬝ᵥ x + y ⬝ᵥ y - 2 * (x ⬝ᵥ y) := by
  rw [measure_sq,dotProduct,dotProduct,dotProduct,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma gram_measure (A : Slots G V) (h : ∀ i j, p i ⬝ᵥ p j = q i ⬝ᵥ q j) :
    measure A p = measure A q := by
  apply congrArg (pick A)
  funext i
  simp only [measurements,quadratic,h]

lemma stable (A : Slots G V) (M : StressMatrix n) (o : Fin n) (p : Config n 3) :
    Orbit.Stable (fiber A M o p) := by
  intro x hx Q rot
  refine ⟨matrix_mem hx.1 Q,Eq.trans (gram_measure A ?_) hx.2⟩
  exact fun i j => congrFun (congrFun (Orbit.gram_orthogonal Q rot x) i) j

lemma gram_unique (hg : GGR G V) (ho : o ∈ V) (g : Parameterized G V p M)
    (c : Chart (tangent G V p M) S) (hq : q ∈ fiber S M o p) :
    ∀ i j, pinAt V o p i ⬝ᵥ pinAt V o p j = q i ⬝ᵥ q j := by
  have eq := c.eq (g.linear_image hq.1.1) (g.linear_image g.2.1.coordinate) hq.2
  have dist (i) (hi : i ∈ V) (j) (hj : j ∈ V) :
      measureP 2 (pinAt V o p i) (pinAt V o p j) = measureP 2 (q i) (q j) := by
    rw [← hg p g.1 q (equivalent_of_measurements eq) i hi j hj]
    have a (x y : Point 3) : measureP 2 x y = (x-y) ⬝ᵥ (x-y) := by
      simp [measure_sq,dotProduct,pow_two]
    rw [a,a,pin_diff o hi hj]
  have norm (i) (hi : i ∈ V) : pinAt V o p i ⬝ᵥ pinAt V o p i = q i ⬝ᵥ q i := by
    have h := dist i hi o ho
    rw [hq.1.2.1,(base_mem g.2.1 S o).1.2.1] at h
    simpa [quadratic] using h
  intro i j
  by_cases hi : i ∈ V
  · by_cases hj : j ∈ V
    · have h := dist i hi j hj
      rw [quadratic,quadratic,norm i hi,norm j hj] at h
      linarith
    simp [hq.1.2.2 _ hj,pinAt,hj]
  simp [hq.1.2.2 _ hi,pinAt,hi]

lemma chart (g : Parameterized G V p M) (conn : Conn G V 4) (ho : o ∈ V) :
    ∃ S, Chart (tangent G V p M) S := by
  apply chart_exists
  refine ⟨_,g.linear_image g.2.1.coordinate,?_⟩
  have pos (i : Edge (restrict G V)) : 0 ≤ measurements (restrict G V) 2 p i := by
    rw [measurements,measure_sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (conn.degree ho))
  obtain ⟨m,a⟩ := mem_filter.mp hj
  have ne : p o ≠ p j := fun e => a.ne (congrArg Prod.fst
    (g.1.injective (a₁ := (o,0)) (a₂ := (j,0)) (congrFun e 0)))
  intro z
  have zero := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp z
  rcases lt_or_gt_of_ne a.ne with l|l
  · exact sq_ne ne (zero ⟨(o,j),l,ho,m,a⟩ (mem_univ _))
  exact sq_ne ne.symm (zero ⟨(j,o),l,m,ho,a.symm⟩ (mem_univ _))

end Rigidity.E3.GHT
