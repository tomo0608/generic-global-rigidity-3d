module

public import Rigidity.Euclidean3.Stress.RegularFiber

@[expose] public section

/-! Properness for the selected measurement coordinates. The slot
indexed by none fixes the sum of the squared edge lengths. Bounds on
the edges propagate to all active vertices along paths from the pin. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {o : Fin n}
    {M : StressMatrix n} {A : Slots G V} {p x : Config n 3} {i j : Fin n}

lemma measure_continuous (A : Slots G V) : Continuous (measure A) := by
  have h : Continuous (measurements (restrict G V) 2 (d := 3)) := by
    apply continuous_pi
    intro e
    simp only [measurements,measure_sq]
    fun_prop
  exact (pick A).continuous_of_finiteDimensional.comp h

lemma total_bound (total : none ∈ A) (m : x ∈ fiber A M o p)
    (hi : i ∈ V) (hj : j ∈ V) (adj : G.Adj i j) (k : Fin 3) :
    |x i k - x j k| ≤ 1 + ∑ e, measurements (restrict G V) 2 p e := by
  have sum_eq : (∑ e, measurements (restrict G V) 2 x e) =
      ∑ e, measurements (restrict G V) 2 p e := congrFun m.2 ⟨none,total⟩
  have pos (e : Edge (restrict G V)) : 0 ≤ measurements (restrict G V) 2 x e := by
    rw [measurements,measure_sq]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have le (e : Edge (restrict G V)) :
      (x (src e) k - x (dst e) k)^2 ≤ ∑ a, measurements (restrict G V) 2 p a := by
    rw [← sum_eq]
    apply le_trans _ (single_le_sum (fun a _ => pos a) (mem_univ e))
    rw [measurements,measure_sq]
    exact single_le_sum (f := fun r => (x (src e) r - x (dst e) r)^2)
      (fun a _ => sq_nonneg _) (mem_univ k)
  have bound : (x i k - x j k)^2 ≤ ∑ a, measurements (restrict G V) 2 p a := by
    rcases lt_or_gt_of_ne adj.ne with l|l
    · exact le ⟨(i,j),l,hi,hj,adj⟩
    rw [sub_sq_comm]
    exact le ⟨(j,i),l,hj,hi,adj.symm⟩
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (x i k - x j k - 1),sq_nonneg (x i k - x j k + 1)]

lemma via_bound (total : none ∈ A) (path : Via G V i j) (hi : i ∈ V) (hj : j ∈ V)
    (M : StressMatrix n) (o : Fin n) (p : Config n 3) :
    ∃ B : ℝ, ∀ x ∈ fiber A M o p, ∀ k, |x i k - x j k| ≤ B := by
  induction path with
  | refl => exact ⟨0,fun _ _ _ => by simp⟩
  | edge a => exact ⟨_,fun _ m k => total_bound total m hi hj a k⟩
  | @join i j l hl _ _ left right =>
    obtain ⟨B,b⟩ := left hi hl
    obtain ⟨C,c⟩ := right hl hj
    exact ⟨B + C,fun x m k => (abs_sub_le _ (x l k) _).trans (add_le_add (b x m k) (c x m k))⟩

theorem fiber_compact (hg : Conn G V 4) (ho : o ∈ V) (total : none ∈ A) :
    IsCompact (fiber A M o p) := by
  have bounded (i : Fin n) : ∃ B : ℝ, ∀ x ∈ fiber A M o p, ∀ k, |x i k| ≤ B := by
    by_cases hi : i ∈ V
    · have path : Via G V i o := by
        simpa using hg.2 ∅ (empty_subset _) (by simp) i (by simp [hi]) o (by simp [ho])
      obtain ⟨B,h⟩ := via_bound total path hi ho M o p
      exact ⟨B,fun x m k => by simpa [m.1.2.1] using h x m k⟩
    exact ⟨0,fun x m k => by simp [m.1.2.2 _ hi]⟩
  choose B h using bounded
  let R : Config n 3 := fun i _ => B i
  have closed : IsClosed (fiber A M o p) :=
    (pinnedSpace M V o).closed_of_finiteDimensional.inter
      (isClosed_eq (measure_continuous A) continuous_const)
  apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset closed
  exact fun x m => ⟨fun i k => (abs_le.mp (h i x m k)).1,fun i k => (abs_le.mp (h i x m k)).2⟩

end Rigidity.E3.GHT
