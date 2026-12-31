module

public import Rigidity.Euclidean3.Geometry.LocalBound

@[expose] public section

/-! The ordinary Euclidean rank axioms from the kernel of the differential. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V X : Finset (Fin n)} {F D : Pairs n} {p u : Config n 3}

def vel (p u : Config n 3) (i j : Fin n) : ℝ := (p i - p j) ⬝ᵥ (u i - u j)

lemma vel_comm (p u : Config n 3) (i j : Fin n) : vel p u i j = vel p u j i := by
  unfold vel
  rw [← neg_sub (p j),← neg_sub (u j),neg_dotProduct,dotProduct_neg,neg_neg]

lemma eval_row {G : Graph n} (e : Edge G) (p u : Config n 3) :
    rowMap G 2 p u e = vel p u e.val.1 e.val.2 := by
  change rate (weights G 2 p) u e = _
  have we (i : Slot G 3) : weights G 2 p i = diff p i := by
    unfold weights
    rw [show (2:ℝ) - 1 = 1 by norm_num,Real.rpow_one]
    split
    · rename_i neg
      rw [abs_of_neg neg]; ring
    rename_i pos
    rw [abs_of_nonneg (le_of_not_gt pos),one_mul]
  simp only [rate,we]
  rfl

def flex (V : Finset (Fin n)) (p : Config n 3) (F : Pairs n) :=
  LinearMap.ker (rowMap (restrict (graphOf F) V) 2 p)

lemma edge_of_pairs (fs : F ⊆ pairs V) (e : Edge (restrict (graphOf F) V)) : e.val ∈ F := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp e.property.2.2.2 with ⟨_,m | m⟩
  · exact m
  exact (not_lt_of_ge e.property.1.le (mem_filter.mp (fs m)).2).elim

def asEdge (fs : F ⊆ pairs V) (e : F) : Edge (restrict (graphOf F) V) :=
  let h := mem_filter.mp (fs e.property)
  ⟨e.val,h.2,(mem_product.mp h.1).1,(mem_product.mp h.1).2,
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h.2.ne,.inl e.property⟩⟩

lemma mem_flex (fs : F ⊆ pairs V) :
    u ∈ flex V p F ↔ ∀ e ∈ F, vel p u e.1 e.2 = 0 := by
  rw [flex,LinearMap.mem_ker]
  constructor
  · intro h e he
    exact (eval_row (asEdge fs ⟨e,he⟩) p u).symm.trans (congrFun h _)
  intro h
  funext e
  exact (eval_row e p u).trans (h _ (edge_of_pairs fs e))

lemma flex_anti (sub : F ⊆ D) (ds : D ⊆ pairs V) : flex V p D ≤ flex V p F :=
  fun _ h => (mem_flex (Subset.trans sub ds)).mpr fun e he => (mem_flex ds).mp h e (sub he)

lemma rank_null (hp : AlgebraicGeneric p) (V : Finset (Fin n)) (F : Pairs n) :
    euclideanRank V F + Module.finrank ℝ (flex V p F) = Module.finrank ℝ (Config n 3) := by
  rw [euclideanRank,rank_at_generic hp]
  exact (rowMap _ _ _).finrank_range_add_finrank_ker

lemma rank_bound (fs : F ⊆ pairs V) : euclideanRank V F ≤ F.card := by
  obtain ⟨p,hp⟩ := generic_exists n
  rw [euclideanRank,rank_at_generic hp,rowRank]
  refine le_trans (Submodule.finrank_le _) ?_
  rw [Module.finrank_pi,← Fintype.card_coe F]
  exact Fintype.card_le_of_injective (fun e => ⟨e.val,edge_of_pairs fs e⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun t : F => t.val) h))

lemma rank_inc (sub : F ⊆ D) (ds : D ⊆ pairs V) : euclideanRank V F ≤ euclideanRank V D := by
  obtain ⟨p,hp⟩ := generic_exists n
  have h := Submodule.finrank_mono (flex_anti (p := p) sub ds)
  have f := rank_null hp V F
  have d := rank_null hp V D
  omega

lemma rank_strict (hp : AlgebraicGeneric p) (sub : F ⊆ D) (ds : D ⊆ pairs V)
    (hu : u ∈ flex V p F) (out : u ∉ flex V p D) :
    euclideanRank V F < euclideanRank V D := by
  apply lt_of_le_of_ne (rank_inc sub ds)
  intro eq
  have f := rank_null hp V F
  have d := rank_null hp V D
  have h : flex V p D = flex V p F :=
    Submodule.eq_of_le_of_finrank_eq (flex_anti sub ds) (by omega)
  exact out (h.symm ▸ hu)

lemma rank_submod (fs : F ⊆ pairs V) (ds : D ⊆ pairs V) :
    euclideanRank V (F ∪ D) + euclideanRank V (F ∩ D) ≤ euclideanRank V F + euclideanRank V D := by
  obtain ⟨p,hp⟩ := generic_exists n
  have eq : flex V p (F ∪ D) = flex V p F ⊓ flex V p D := by
    apply le_antisymm (le_inf (flex_anti subset_union_left (union_subset fs ds))
      (flex_anti subset_union_right (union_subset fs ds)))
    intro u hu
    apply (mem_flex (union_subset fs ds)).mpr
    intro e he
    exact (mem_union.mp he).elim ((mem_flex fs).mp hu.1 e) ((mem_flex ds).mp hu.2 e)
  have le : flex V p F ⊔ flex V p D ≤ flex V p (F ∩ D) :=
    sup_le (flex_anti inter_subset_left fs) (flex_anti inter_subset_right ds)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (flex V p F) (flex V p D)
  rw [← eq] at dim
  have a := Submodule.finrank_mono le
  have b := rank_null hp V F
  have c := rank_null hp V D
  have d := rank_null hp V (F ∪ D)
  have e := rank_null hp V (F ∩ D)
  omega

end Rigidity.E3
