module

public import Rigidity.Euclidean3.Geometry.PairSets
public import Rigidity.Euclidean3.Elimination.Sequence

@[expose] public section

/-! Shell operations for lifting the obstruction in Theorem 19.
Inserting a previously unused vertex in one block preserves every old
intersection. Appending a new block charges only its previously unseen pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.CoverLift

variable {n : ℕ} {V U X Y : Finset (Fin n)} {v : Fin n} {A B L : Blocks n}

lemma widen (sh : Shell U 3 L) (sub : U ⊆ V) : Shell V 3 L :=
  ⟨fun _ h => ⟨Subset.trans (sh.size _ h).1 sub,(sh.size _ h).2⟩,sh.overlap,sh.order⟩

lemma vs (sh : Shell U 3 L) : vertices L ⊆ U := by
  intro i h
  obtain ⟨Z,hZ,hi⟩ := mem_biUnion.mp h
  exact (sh.size _ (List.mem_toFinset.mp hZ)).1 hi

lemma snoc (sh : Shell V 3 L) (xs : X ⊆ V) (xn : 5 ≤ X.card)
    (thin : ∀ Y ∈ L, (Y ∩ X).card ≤ 3) (order : (X ∩ vertices L).card ≤ 4) :
    Shell V 3 (L ++ [X]) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨sh.overlap,by simp,?_⟩,?_⟩
  · intro Y h
    rcases List.mem_append.mp h with h|h
    · exact sh.size Y h
    rw [List.mem_singleton.mp h]
    exact ⟨xs,xn⟩
  · intro Y h Z hz
    rw [List.mem_singleton.mp hz]
    exact thin Y h
  intro P Y Q eq
  cases Q using List.reverseRecOn with
  | nil =>
    have len : L.length = P.length := by simpa using congrArg List.length eq
    have a := List.append_inj_left eq len
    have b : X = Y := by simpa using List.append_inj_right eq len
    subst P Y
    exact order
  | append_singleton B Z =>
    rw [← List.cons_append,← List.append_assoc] at eq
    have len : L.length = (P ++ Y :: B).length := by
      have h := congrArg List.length eq
      simp at h ⊢
      omega
    exact sh.order P Y B (List.append_inj_left eq len)

lemma value_widen (sh : Shell U 3 L) (sub : U ⊆ V) : value V L = value U L := by
  unfold value
  congr 1
  symm
  apply sum_subset (pairs_mono sub)
  intro e _ out
  have z : (L.filter fun Y => decide (e ∈ pairs Y)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro Y hy
    simp only [decide_eq_true_eq]
    exact fun mem => out (pairs_mono (sh.size _ hy).1 mem)
  simp [multiplicity,z]

lemma grow_shell (hv : v ∈ V) (sh : Shell (V.erase v) 3 (A ++ X :: B)) :
    Shell V 3 (A ++ insert v X :: B) := by
  induction B using List.reverseRecOn with
  | nil =>
    obtain ⟨sa,sub⟩ := shell_prefix sh
    obtain ⟨xs,xn⟩ := sh.size X (by simp)
    have out : v ∉ vertices A := fun h => (mem_erase.mp (sub h)).1 rfl
    refine snoc (widen sa (Subset.trans sub (erase_subset _ _)))
      (insert_subset hv (Subset.trans xs (erase_subset _ _)))
      (xn.trans (card_le_card (subset_insert _ _))) ?_ ?_
    · intro Y hy
      have le := (List.pairwise_append.mp sh.overlap).2.2 Y hy X (by simp)
      refine le_trans (card_le_card ?_) le
      intro i hi
      obtain ⟨iy,ix⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨iy,(mem_insert.mp ix).resolve_left fun e =>
        out (e ▸ mem_vertices hy iy)⟩
    refine le_trans (card_le_card ?_) (sh.order A X [] rfl)
    intro i hi
    obtain ⟨ix,ia⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨(mem_insert.mp ix).resolve_left fun e => out (e ▸ ia),ia⟩
  | append_singleton B Y ih =>
    rw [← List.cons_append,← List.append_assoc] at sh ⊢
    obtain ⟨sa,sub⟩ := shell_prefix sh
    obtain ⟨ys,yn⟩ := sh.size Y (by simp)
    have out : v ∉ Y := fun h => (mem_erase.mp (ys h)).1 rfl
    refine snoc (ih (widen sa sub)) (Subset.trans ys (erase_subset _ _)) yn ?_ ?_
    · intro Z hz
      have old := fun T ht => (List.pairwise_append.mp sh.overlap).2.2 T ht Y (by simp)
      simp only [List.mem_append,List.mem_cons] at hz
      rcases hz with h | rfl | h
      · exact old _ (by simp [h])
      · refine le_trans (card_le_card ?_) (old X (by simp))
        intro i hi
        obtain ⟨ix,iy⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨(mem_insert.mp ix).resolve_left fun e => out (e ▸ iy),iy⟩
      exact old _ (by simp [h])
    refine le_trans (card_le_card ?_) (sh.order _ Y [] rfl)
    intro i hi
    obtain ⟨iy,ia⟩ := mem_inter.mp hi
    obtain ⟨Z,hz,iz⟩ := mem_biUnion.mp ia
    have hz' := List.mem_toFinset.mp hz
    simp only [List.mem_append,List.mem_cons] at hz'
    refine mem_inter.mpr ⟨iy,?_⟩
    rcases hz' with h|rfl|h
    · exact mem_vertices (Y := Z) (by simp [h]) iz
    · exact mem_vertices (Y := X) (by simp)
        ((mem_insert.mp iz).resolve_left fun e => out (e ▸ iy))
    exact mem_vertices (Y := Z) (by simp [h]) iz

lemma grow_cost (sh : Shell (V.erase v) 3 (A ++ X :: B)) :
    value V (A ++ insert v X :: B) ≤ value (V.erase v) (A ++ X :: B) + 3 := by
  have out : v ∉ X := fun h => (mem_erase.mp ((sh.size X (by simp)).1 h)).1 rfl
  rw [← value_widen sh (erase_subset _ _)]
  have le : (∑ e ∈ pairs V, ((multiplicity (A ++ X :: B) e - 1 : ℕ) : ℤ)) ≤
      ∑ e ∈ pairs V, ((multiplicity (A ++ insert v X :: B) e - 1 : ℕ) : ℤ) := by
    apply sum_le_sum
    intro e _
    have imp : e ∈ pairs X → e ∈ pairs (insert v X) := fun h => pairs_mono (subset_insert _ _) h
    by_cases a : e ∈ pairs X
    · simp [multiplicity,a,imp a]
    by_cases b : e ∈ pairs (insert v X) <;> simp [multiplicity,a,b]
    omega
  simp only [value,List.map_append,List.map_cons,List.sum_append,List.sum_cons,capacity,
    card_insert_of_notMem out] at *
  omega

end Rigidity.E3.CoverLift
