module

public import Rigidity.Euclidean3.Geometry.Piecewise

@[expose] public section

/-! Hinge count with the distinguished nine-set placed first.
Charge an extra repeated pair only when it brings a fresh vertex of Y. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V X Y Z : Finset (Fin n)} {L : Blocks n}

def hinges (V Y : Finset (Fin n)) (L : Blocks n) : ℤ :=
  (L.map capacity).sum - value V L + (covered L ∩ pairs Y).card

lemma hinges_snoc (sh : Shell V 3 (L ++ [X])) (Y : Finset (Fin n)) :
    hinges V Y (L ++ [X]) = hinges (vertices L) Y L +
      (((covered L ∪ pairs Y) ∩ pairs X).card : ℤ) := by
  have a := value_snoc sh
  have eq (B C D : Pairs n) :
      ((B ∪ C) ∩ D).card + (B ∩ C).card =
      ((B ∪ D) ∩ C).card + (B ∩ D).card := by
    have e := card_union_add_card_inter (B ∩ D) (C ∩ D)
    have f := card_union_add_card_inter (B ∩ C) (C ∩ D)
    rw [show B ∩ D ∩ (C ∩ D) = B ∩ C ∩ (C ∩ D) by ext; simp] at e
    rw [union_inter_distrib_right,union_inter_distrib_right,inter_comm D C]
    omega
  have b := eq (covered L) (pairs X) (pairs Y)
  unfold hinges
  rw [covered_snoc,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  omega

lemma pairs_small (s : Z.card ≤ 2) : (pairs Z).card ≤ 1 := by
  have h := pairs_twice Z
  interval_cases Z.card <;> omega

lemma fresh_bound (L : Blocks n) (xy : (X ∩ Y).card ≤ 2) :
    ((covered L ∪ pairs Y) ∩ pairs X).card + (vertices L ∩ Y).card ≤
      (pairs (X ∩ vertices L)).card + (vertices (L ++ [X]) ∩ Y).card := by
  have old : vertices L ∩ Y ⊆ vertices (L ++ [X]) ∩ Y := by
    apply inter_subset_inter _ (Subset.refl _)
    intro i h
    obtain ⟨Z,hz,iz⟩ := mem_biUnion.mp h
    exact mem_vertices (List.mem_append.mpr (.inl (List.mem_toFinset.mp hz))) iz
  have a := card_le_card old
  have sub : (covered L ∪ pairs Y) ∩ pairs X ⊆
      pairs (X ∩ vertices L) ∪ pairs (X ∩ Y) := by
    rw [← pairs_inter,← pairs_inter,← inter_union_distrib_left,inter_comm]
    exact inter_subset_inter (Subset.refl _) (union_subset_union covered_subset (Subset.refl _))
  have k := card_le_card sub
  by_cases h : vertices (L ++ [X]) ∩ Y ⊆ vertices L ∩ Y
  · have r : X ∩ Y ⊆ X ∩ vertices L := by
      intro i m
      obtain ⟨u,v⟩ := mem_inter.mp m
      have e := mem_vertices (show X ∈ L ++ [X] by simp) u
      exact mem_inter.mpr ⟨u,(mem_inter.mp (h (mem_inter.mpr ⟨e,v⟩))).1⟩
    rw [union_eq_left.mpr (pairs_mono r)] at k
    omega
  have l := card_lt_card (show vertices L ∩ Y ⊂ vertices (L ++ [X]) ∩ Y from ⟨old,h⟩)
  have u := card_union_le (pairs (X ∩ vertices L)) (pairs (X ∩ Y))
  have b := pairs_small xy
  omega


lemma hinges_bound (sh : Shell V 2 L) (thin : ∀ X ∈ L, (X ∩ Y).card ≤ 2) :
    hinges V Y L ≤ ((vertices L ∩ Y).card : ℤ) +
      (if L.length ≤ 1 then 0 else 6 * (L.length : ℤ) - 11) := by
  induction L using List.reverseRecOn generalizing V with
  | nil => simp [hinges,covered,value,multiplicity]
  | append_singleton A X ih =>
    have s := (shell_prefix sh.weaken).1
    have h := ih (V := vertices A) ⟨s.size,(List.pairwise_append.mp sh.overlap).1,s.order⟩
      (fun _ k => thin _ (by simp [k]))
    have t := fresh_bound A (thin X (by simp))
    have a := sh.order A X [] rfl
    have b := pairs_twice (X ∩ vertices A)
    have c : (pairs (X ∩ vertices A)).card ≤ 6 := by
      interval_cases (X ∩ vertices A).card <;> omega
    rw [hinges_snoc sh.weaken,List.length_append,List.length_singleton]
    by_cases z : A = []
    · subst A
      simp [vertices,pairs] at t
      simp at h
      simp [vertices,pairs] at h ⊢
      omega
    have r : 0 < A.length := List.length_pos_iff.mpr z
    by_cases e : A.length = 1
    · have k : (X ∩ vertices A).card ≤ 2 := by
        obtain ⟨Z,rfl⟩ := List.length_eq_one_iff.mp e
        have l := (List.pairwise_append.mp sh.overlap).2.2 Z (by simp) X (by simp)
        simpa [vertices,inter_comm] using l
      have u := pairs_small k
      split_ifs at h ⊢ <;> omega
    split_ifs at h ⊢ <;> omega

theorem hinges_upper (sh : Shell V 2 L) (thin : ∀ X ∈ L, (X ∩ Y).card ≤ 2)
    (yn : Y.card = 9) (ne : L ≠ []) : hinges V Y L < 6 * (L.length : ℤ) := by
  have h := hinges_bound sh thin
  have s := card_le_card (show vertices L ∩ Y ⊆ Y from inter_subset_right)
  have pos := List.length_pos_iff.mpr ne
  split_ifs at h
  · obtain ⟨Z,rfl⟩ := List.length_eq_one_iff.mp (show L.length = 1 by omega)
    have t := thin Z (by simp)
    have v : vertices [Z] = Z := by simp [vertices]
    rw [v] at h
    omega
  omega

end Rigidity.E3
