module

public import Rigidity.Euclidean3.Covers.Hinges

@[expose] public section

/-! A nine-set followed by a two-thin shell with independent repeated
pairs cannot be globally rigid at equality unless the shell is empty. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V Y : Finset (Fin n)} {L : Blocks n}
  {F D : Pairs n}

lemma independent_sub (ds : D ⊆ pairs V) (ind : euclideanRank V D = D.card)
    (sub : F ⊆ D) : euclideanRank V F = F.card := by
  have a := (euclidean_matroid V).rank_step ds sub
  have b := rank_bound (Subset.trans sub ds)
  have h := card_sdiff_add_card_eq_card sub
  omega

theorem no_blocks (kernel : Source.ght44) (hg : GGR G V) (ys : Y ⊆ V) (yn : Y.card = 9)
    (sh : Shell V 2 L) (thin : ∀ X ∈ L, (X ∩ Y).card ≤ 2)
    (sub : edges G V ⊆ covered L ∪ pairs Y)
    (eq : value V L + capacity Y - ((covered L ∩ pairs Y).card : ℤ) = capacity V)
    (ind : euclideanRank V (covered L ∩ pairs Y) = (covered L ∩ pairs Y).card) : L = [] := by
  obtain ⟨p,hp⟩ := generic_exists n
  have size : 5 ≤ V.card := by have := card_le_card ys; omega
  have qs := pairs_mono ys
  obtain ⟨fs,b⟩ := (euclidean_matroid V).shell_bound size sh.weaken (Subset.refl _)
  have r := rank_inc sub (union_subset fs qs)
  rw [euclideanRank_edges,(hg.rigid size).2] at r
  have u := (euclidean_matroid V).clique_upper size ys (by omega)
  have sm := rank_submod fs qs
  have full : (euclideanRank V (covered L) : ℤ) = value V L := by
    unfold capacity at eq u
    omega
  have mod : euclideanRank V (covered L) + euclideanRank V (pairs Y) ≤
      euclideanRank V (covered L ∪ pairs Y) + euclideanRank V (covered L ∩ pairs Y) := by
    unfold capacity at eq u
    omega
  have big : ∀ X ∈ Y :: L, 4 ≤ X.card := by
    intro X hx
    rcases List.mem_cons.mp hx with rfl|k
    · omega
    exact le_trans (by decide : 4 ≤ 5) (sh.size X k).2
  have glue (x) (a : ∀ X ∈ Y :: L, AffineValues X p x) : AffineValues V p x := by
    apply (kernel G V size p hp).mp hg
    have k := shell_attained (x := x) hp size sh.weaken (Subset.refl _) full
      (fun _ h => a _ (List.mem_cons_of_mem _ h))
    exact (Attained.paste hp fs qs mod k (a Y (by simp)).attained).shared sub
  have low := hinge_lower hp (by omega : 4 ≤ V.card) big glue
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons] at low
  by_contra ne
  have hi := hinges_upper sh thin yn ne
  unfold hinges at hi
  omega

end Rigidity.E3
