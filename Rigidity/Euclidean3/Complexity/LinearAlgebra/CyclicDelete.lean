module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicLocal
public import Rigidity.Euclidean3.LocalRigidity.CircuitPick

@[expose] public section

/-! Project a circuit through a completed neighbourhood. Adjoining
the filled star to the old edges costs exactly three ranks, with or
without a marked edge outside the resulting clique. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Cyclic
variable {n : ℕ} {G : Graph n} {V N : Finset (Fin n)} {v : Fin n}
  {C F D : Pairs n} {e : Fin n × Fin n}

lemma fill_rank (hv : v ∈ V) (ns : N ⊆ V.erase v) (big : 4 ≤ N.card)
    (ds : D ⊆ pairs (V.erase v)) (np : pairs N ⊆ D) :
    euclideanRank V (D ∪ pairs (insert v N)) = euclideanRank V D + 3 := by
  let W := V.erase v
  let X := insert v N
  let E := D ∪ pairs X
  have ws : W ⊆ V := erase_subset _ _
  have wn : W.card = V.card - 1 := card_erase_of_mem hv
  have out : v ∉ W := notMem_erase _ _
  have xs : X ⊆ V := insert_subset hv (Subset.trans ns ws)
  have xn : X.card = N.card + 1 := card_insert_of_notMem (fun h => out (ns h))
  have lo := big.trans (card_le_card ns)
  change 4 ≤ W.card at lo
  have size : 5 ≤ V.card := by omega
  have dv := Subset.trans ds (pairs_mono ws)
  have es : E ⊆ pairs V := union_subset dv (pairs_mono xs)
  have k := rank_submod dv (pairs_mono xs)
  have lim := rank_inc (subset_inter np (pairs_mono (subset_insert v N)))
    (Subset.trans inter_subset_left dv)
  rw [clique_rank size xs (by omega)] at k
  rw [clique_rank size (Subset.trans ns ws) big] at lim
  have small := clique_rank size ws lo
  have large := clique_rank size (Subset.refl _) (by omega)
  obtain ⟨Y,ys,yn⟩ := exists_subset_card_eq (show 3 ≤ N.card by omega)
  have lower : euclideanRank V (pairs V) ≤ euclideanRank V (pairs W ∪ E) := by
    have sub : pairs W ∪ pairs (insert v Y) ⊆ pairs W ∪ E :=
      union_subset_union (Subset.refl _) (Subset.trans (pairs_mono (insert_subset_insert v ys))
        subset_union_right)
    have all := union_subset (pairs_mono ws) es
    exact ((euclidean_matroid V).extend_triangle hv out ws (Subset.trans ys ns) yn
      (Subset.trans sub all) (by rw [show insert v W = V from insert_erase hv])).trans
      (rank_inc sub all)
  have s := rank_submod (pairs_mono ws) es
  have t := rank_inc (subset_inter ds (show D ⊆ E from subset_union_left))
    (Subset.trans inter_subset_right es)
  change euclideanRank V E + _ ≤ _ at k
  change _ ≤ euclideanRank V (D ∩ pairs X) at lim
  change _ ≤ euclideanRank V (pairs W ∩ E) at t
  change euclideanRank V E = _
  omega

lemma transfer (cs : C ⊆ F) (fs : F ⊆ pairs V) (he : e ∈ C)
    (nc : euclideanRank V (C.erase e) = euclideanRank V C) :
    euclideanRank V (F.erase e) = euclideanRank V F := by
  have sub := Subset.trans cs fs
  have er := Subset.trans (erase_subset e F) fs
  have sm := rank_submod sub er
  have u := rank_inc (show F ⊆ C ∪ F.erase e from by
    intro i hi
    by_cases k : i = e
    · subst i
      exact mem_union_left _ he
    exact mem_union_right _ (mem_erase.mpr ⟨k,hi⟩)) (union_subset sub er)
  have l := rank_inc (subset_inter (erase_subset e C) (erase_subset_erase _ cs))
    (Subset.trans inter_subset_left sub)
  exact le_antisymm (rank_inc (erase_subset _ _) fs) (by omega)

end Rigidity.E3.Cyclic
