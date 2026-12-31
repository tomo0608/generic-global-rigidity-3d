module

public import Rigidity.Euclidean3.Geometry.CommonFour

@[expose] public section

/-! A mechanism in the deletion necessarily changes a neighbour distance.
Otherwise its rigid motion on the star extends across the deleted vertex. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p u : Config n 3} {v : Fin n}

lemma moving_remainder (s : OneStep G V v) (hp : AlgebraicGeneric p) :
    ∃ u, FixedAt G (V.erase v) p u ∧
      ∃ i ∈ V.erase v, ∃ j ∈ V.erase v, vel p u i j ≠ 0 := by
  let H := V.erase v
  have hs : H ⊆ V := erase_subset _ _
  have size := s.1.2.1.1
  have sz : H.card = V.card - 1 := card_erase_of_mem s.1.1
  have inc : ¬ flex V p (edges G H) ≤ flex V p (pairs H) := by
    intro le
    have a := Submodule.finrank_mono le
    have b := rank_null hp V (edges G H)
    have c := rank_null hp V (pairs H)
    rw [rank_inside hs] at b
    rw [clique_rank size hs (by omega)] at c
    have k : 3 * H.card - 6 - rank G H = 1 := s.2
    omega
  obtain ⟨u,m,out⟩ := Set.not_subset.mp
    (show ¬ (flex V p (edges G H) : Set (Config n 3)) ⊆ (flex V p (pairs H) : Set (Config n 3)) from inc)
  refine ⟨u,(fixed_flex hs).mpr m,?_⟩
  by_contra! all
  apply out
  apply (mem_flex (pairs_mono hs)).mpr
  intro e me
  obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp me).1
  exact all _ i _ j

lemma active_star (s : OneStep G V v) (hp : AlgebraicGeneric p) :
    ∃ u, FixedAt G (V.erase v) p u ∧ Star.incident (nbr G V v) v p u ∉
      LinearMap.range (Star.radial (nbr G V v) v p) := by
  obtain ⟨y,m,i,hi,j,hj,ne⟩ := moving_remainder s hp
  refine ⟨y,m,?_⟩
  rintro ⟨z,h⟩
  let w : Config n 3 := fun t => if t = v then y t + z else y t
  have eq (t) (e : t ∈ V.erase v) : w t = y t := if_neg (mem_erase.mp e).1
  have bar (t) (e : t ∈ nbr G V v) : vel p w t v = 0 := by
    have a : (p t - p v) ⬝ᵥ z = vel p y t v := congrFun h ⟨t,e⟩
    rw [vel,eq _ (nbr_subset e),show w v = _ from if_pos rfl,← sub_sub,
      dotProduct_sub (p t - p v) (y t - y v),a]
    exact sub_self _
  have f : FixedAt G V p w := by
    intro a ha b hb edge
    by_cases av : a = v
    · subst a; rw [vel_comm]; exact bar _ (mem_filter.mpr ⟨hb,edge⟩)
    by_cases bv : b = v
    · subst b; exact bar _ (mem_filter.mpr ⟨ha,edge.symm⟩)
    have u := mem_erase.mpr ⟨av,ha⟩
    have t := mem_erase.mpr ⟨bv,hb⟩
    rw [vel,eq _ u,eq _ t]
    exact m _ u _ t edge
  have big := s.1.2.1.1
  have k := s.1.2.2.1.1.fixed big (Subset.refl _) (by omega) hp
    (fun _ _ _ => rfl) f (mem_erase.mp hi).2 (mem_erase.mp hj).2
  rw [vel,eq _ hi,eq _ hj] at k
  exact ne k

lemma missing_star (s : OneStep G V v) :
    (missing G (V.erase v) (nbr G V v)).Nonempty := by
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨u,m,no⟩ := active_star s hp
  let W := nbr G V v
  by_contra emp
  have old (i) (a : i ∈ W) (j) (b : j ∈ W) : vel p u i j = 0 := by
    have less (x) (l : x ∈ W) (y) (r : y ∈ W) (lt : x < y) : vel p u x y = 0 := by
      apply (closed_iff hp (nbr_subset l) (nbr_subset r) lt.ne).mp _ _ m
      exact by_contra fun k => emp ⟨(x,y),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨l,r⟩,lt⟩,k⟩⟩
    rcases lt_trichotomy i j with lt|rfl|lt
    · exact less _ a _ b lt
    · simp [vel]
    rw [vel_comm]
    exact less _ b _ a lt
  have out : v ∉ W := fun h => (mem_erase.mp (nbr_subset h)).1 rfl
  have eq : (insert v W).erase v = W := erase_insert out
  have size : 4 ≤ W.card := s.1.2.1.degree s.1.1
  obtain ⟨z,h⟩ := extend_fixed (u := u) hp (mem_insert_self v W)
    (by rw [card_insert_of_notMem out]; omega) (by rw [eq]; exact old)
  rw [eq] at h
  exact no ⟨z,funext fun i => (h _ i.property).symm⟩

end Rigidity.E3
