module

public import Rigidity.Euclidean3.Geometry.DualRank

@[expose] public section

/-! A set of at most three bars at a new vertex contributes its full
cardinality to the rank, even above an arbitrary graph on the old vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V W Y : Finset (Fin n)} {v : Fin n} {F D E : Pairs n}

lemma triangle_extension (size : 5 ≤ V.card) (hv : v ∈ V) (ys : Y ⊆ V.erase v)
    (yn : Y.card = 3) (fs : F ⊆ pairs (insert v Y) \ pairs (V.erase v))
    (ds : D ⊆ pairs (V.erase v)) :
    euclideanRank V D + F.card ≤ euclideanRank V (D ∪ F) := by
  let W := V.erase v
  change D ⊆ pairs W at ds
  let X := insert v Y
  let P := pairs W ∪ pairs X
  have ws : W ⊆ V := erase_subset _ _
  have out : v ∉ W := notMem_erase _ _
  have wn : W.card = V.card - 1 := card_erase_of_mem hv
  have no : v ∉ Y := fun m => out (ys m)
  have xn : X.card = 4 := by simp [X,no,yn]
  have ps : P ⊆ pairs V := union_subset (pairs_mono ws)
    (pairs_mono (insert_subset hv (Subset.trans ys ws)))
  have grow : euclideanRank V (pairs V) ≤ euclideanRank V P :=
    (euclidean_matroid V).extend_triangle hv out ws ys yn ps
      (by rw [show insert v W = V from insert_erase hv])
  have cnt : (P \ pairs W).card = 3 := by
    have k : P \ pairs W = pairs X \ (pairs X ∩ pairs W) := by
      ext; simp only [P,mem_sdiff,mem_union,mem_inter]; tauto
    have g := card_sdiff_add_card_eq_card (show pairs X ∩ pairs W ⊆ pairs X from inter_subset_left)
    have eq : X ∩ W = Y := by
      ext i
      simp only [X,mem_inter,mem_insert]
      exact ⟨fun ⟨m,k⟩ => m.resolve_left (by rintro rfl; exact out k),
        fun m => ⟨.inr m,ys m⟩⟩
    rw [pairs_inter,eq] at g
    have a := pairs_twice X
    have b := pairs_twice Y
    rw [xn] at a
    rw [yn] at b
    rw [k,pairs_inter,eq]
    omega
  have s : pairs W ∪ F ⊆ P := union_subset subset_union_left
    (Subset.trans (Subset.trans fs sdiff_subset) subset_union_right)
  have upper := (euclidean_matroid V).rank_step ps s
  have minus : P \ (pairs W ∪ F) = (P \ pairs W) \ F := by
    ext; simp only [mem_sdiff,mem_union]; tauto
  rw [minus] at upper
  have ff : F ⊆ P \ pairs W := fun i h =>
    mem_sdiff.mpr ⟨s (mem_union_right _ h),(mem_sdiff.mp (fs h)).2⟩
  have c := card_sdiff_add_card_eq_card ff
  have w : pairs W ⊆ pairs V := pairs_mono ws
  have ss : D ∪ F ⊆ pairs V := Subset.trans (union_subset_union ds (Subset.refl _))
    (Subset.trans s ps)
  have k := rank_submod w ss
  rw [← union_assoc,union_eq_left.mpr ds] at k
  have le := rank_inc (subset_inter ds subset_union_left)
    (Subset.trans (inter_subset_left (s₂ := D ∪ F)) w)
  have big := clique_rank size (Subset.refl V) (by omega)
  have small := clique_rank size ws (by omega)
  omega

lemma part_degree (size : 5 ≤ V.card) (hv : v ∈ V) (es : E ⊆ pairs V)
    (fs : F ⊆ starAt E v)
    (useful : dual V E (starAt E v \ F) < dual V E (starAt E v)) :
    4 ≤ (nbr (graphOf F) V v).card := by
  by_contra! few
  have sz := card_erase_of_mem hv
  obtain ⟨Y,ny,ys,yn⟩ := exists_subsuperset_card_eq
    (show nbr (graphOf F) V v ⊆ V.erase v from nbr_subset) (by omega : _ ≤ 3) (by omega)
  let S := starAt E v
  have sub : F ⊆ pairs (insert v Y) \ pairs (V.erase v) := by
    rintro ⟨i,j⟩ m
    obtain ⟨e,k⟩ := mem_filter.mp (fs m)
    obtain ⟨p,l⟩ := mem_filter.mp (es e)
    obtain ⟨a,b⟩ := mem_product.mp p
    change i < j at l
    change i = v ∨ j = v at k
    rcases k with rfl|rfl
    · have y := ny (mem_filter.mpr ⟨b,(SimpleGraph.fromRel_adj _ _ _).mpr ⟨l.ne,.inl m⟩⟩)
      simp [pairs,l,y]
    have y := ny (mem_filter.mpr ⟨a,(SimpleGraph.fromRel_adj _ _ _).mpr ⟨l.ne.symm,.inr m⟩⟩)
    simp [pairs,l,y]
  have ds : E \ S ⊆ pairs (V.erase v) := by
    rintro ⟨i,j⟩ m
    obtain ⟨e,k⟩ := mem_sdiff.mp m
    have p := es e
    simp only [S,starAt,pairs,mem_filter,mem_product,mem_erase] at k p ⊢
    tauto
  have a := triangle_extension size hv ys yn sub ds
  have eq : E \ (S \ F) = (E \ S) ∪ F := by
    ext e
    have k : e ∈ F → e ∈ E := fun m => (mem_filter.mp (fs m)).1
    simp only [mem_sdiff,mem_union]
    tauto
  change dual V E (S \ F) < dual V E S at useful
  rw [dual,eq,dual] at useful
  have c : (S \ F).card + F.card = S.card := card_sdiff_add_card_eq_card fs
  omega

end Rigidity.E3
