module

public import Rigidity.Euclidean3.Covers.Special

@[expose] public section

/-! Pinning one within-part pair of K₄,₅ makes the nine vertices
infinitesimally rigid. The twenty cross edges are independent. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V A W : Finset (Fin n)} {F : Pairs n}
  {i j : Fin n} {p q : Config n 4}

lemma CommonFour.full_trivial (d : CommonFour G univ W A) (hp : AlgebraicGeneric p)
    (sz : W.card = 5) (m : Motion G p q) (h : TrivialOn W p q) :
    TrivialOn (A ∪ W) p q := by
  obtain ⟨K,sk,fit⟩ := h
  refine ⟨K,sk,fun i hi => ?_⟩
  rcases mem_union.mp hi with a|w
  · have z : q i = -(Kᵀ *ᵥ p i) := by
      apply opposite hp (by omega : 4 ≤ W.card) fit
      intro j hj
      have c := d.2.2 i a j hj
      exact (fixed_iff_closed hp c.1).mpr c q m
    rwa [sk,neg_mulVec,neg_neg] at z
  exact fit _ w

theorem cross_rank (sa : A ⊆ V \ W) (sw : W ⊆ V) (an : A.card = 4)
    (wn : W.card = 5) : euclideanRank V (cross A W) = (cross A W).card := by
  have dis : Disjoint A W := disjoint_left.mpr fun _ h => (mem_sdiff.mp (sa h)).2
  have ys : A ∪ W ⊆ V := union_subset (Subset.trans sa sdiff_subset) sw
  have yn : (A ∪ W).card = 9 := by rw [card_union_of_disjoint dis,an,wn]
  have sz : 5 ≤ V.card := wn.ge.trans (card_le_card sw)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < W.card by omega)
  let P := cross A W
  let e := pairOf i j
  let D := insert e P
  have ds : D ⊆ pairs V := insert_subset (pair_mem (sw hi) (sw hj) ne)
    (Subset.trans (filter_subset _ _) (pairs_mono ys))
  have d := common_of_cross sa sw an (show cross A W ⊆ D from subset_insert e P)
  obtain ⟨x,hx⟩ := generic_exists n
  obtain ⟨a,hy,nz⟩ := generic_scale hx
  have inc : flex V x D ≤ flex V x (pairs (A ∪ W)) := by
    intro u hu
    have m := lift_motion a (mem_row_ker.mp hu)
    have z := m.2 i j ⟨sw hi,sw hj,graphOf_pair (mem_insert_self e P) ne⟩
    obtain ⟨K,sk,fit⟩ := d.lift.full_trivial hy wn m
      (d.lift.trivial hy wn m ne (.inl ⟨hi,hj⟩) z)
    apply (mem_flex (pairs_mono ys)).mpr
    intro b hb
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hb).1
    have k := hom_sigma x u a b.1 b.2
    rw [sigma,fit _ r,fit _ l,skew_pair sk] at k
    exact (mul_eq_zero.mp k.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero (nz _) (nz _)))
  have l := Submodule.finrank_mono inc
  have r := rank_null hx V (pairs (A ∪ W))
  rw [clique_rank sz ys (by omega),yn] at r
  have t := rank_null hx V D
  have c := (euclidean_matroid V).rank_step ds (show P ⊆ D from subset_insert _ _)
  have b : (D \ P).card ≤ 1 := card_le_one.mpr fun x u y w =>
    ((mem_insert.mp (mem_sdiff.mp u).1).resolve_right (mem_sdiff.mp u).2).trans
      ((mem_insert.mp (mem_sdiff.mp w).1).resolve_right (mem_sdiff.mp w).2).symm
  have pc : P.card = 20 := by rw [show P = _ from rfl,cross_card dis,an,wn]
  have ub := rank_bound (show P ⊆ pairs V from Subset.trans (subset_insert e P) ds)
  change euclideanRank V P = P.card
  omega

end Rigidity.E3
