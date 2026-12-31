module

public import Rigidity.Euclidean3.Covers.FlatCyclic
public import Rigidity.Euclidean3.Covers.SpecialReverse

@[expose] public section

/-! Intermediate certificate for the induction on a flat. Its blocks
are cliques, contain all large cliques, and attain the rank upper bound.
Flatness forces distinct maximal cliques to meet in at most two vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Flat
variable {n : ℕ} {G : Graph n} {V X Y W : Finset (Fin n)} {D F : Pairs n}
  {e : Fin n × Fin n} {L : Blocks n}

structure Certificate (V : Finset (Fin n)) (F : Pairs n) (L : Blocks n) : Prop where
  shell : Shell V 3 L
  inside : ∀ X ∈ L, pairs X ⊆ F
  large : ∀ X ⊆ V, 5 ≤ X.card → pairs X ⊆ F → ∃ Y ∈ L, X ⊆ Y
  cost : ((F \ covered L).card : ℤ) + value V L ≤ euclideanRank V F

lemma pair_support (xn : 5 ≤ X.card) (inc : pairs X ⊆ pairs W) : X ⊆ W := by
  intro i hi
  obtain ⟨j,hj,ne⟩ := exists_mem_ne (show 1 < X.card by omega) i
  have h := mem_product.mp (mem_filter.mp (inc (pair_mem hi hj ne.symm))).1
  rcases le_total i j with k|k
  · simpa [pairOf,min_eq_left k] using h.1
  simpa [pairOf,max_eq_left k] using h.2

lemma extend (fs : F ⊆ pairs V) (flat : RankClosure V (euclideanRank V) F = F)
    (xs : X ⊆ V) (xp : pairs X ⊆ F) (yp : pairs Y ⊆ F)
    (meet : 3 ≤ (X ∩ Y).card) {a} (ay : a ∈ Y) (av : a ∈ V) :
    pairs (insert a X) ⊆ F := by
  by_cases ax : a ∈ X
  · rwa [insert_eq_of_mem ax]
  obtain ⟨T,ts,tn⟩ := exists_subset_card_eq meet
  let D := pairs X ∪ pairs (insert a T)
  have df : D ⊆ F := union_subset xp
    (Subset.trans (pairs_mono (insert_subset ay (Subset.trans ts inter_subset_right))) yp)
  have tx := Subset.trans ts inter_subset_left
  have dv := Subset.trans df fs
  have ds : D ⊆ pairs (insert a X) :=
    union_subset (pairs_mono (subset_insert _ _)) (pairs_mono (insert_subset_insert a tx))
  have up := (euclidean_matroid V).extend_triangle av ax xs tx tn ds (Subset.refl _)
  intro p h
  have all := pairs_mono (insert_subset av xs)
  have le := rank_inc (insert_subset h ds) all
  have lo := rank_inc (subset_insert p D) (insert_subset (all h) dv)
  change euclideanRank V (pairs (insert a X)) ≤ euclideanRank V D at up
  exact inside_flat fs flat df (mem_filter.mpr ⟨all h,by omega⟩)

lemma Certificate.maximal (c : Certificate V F L) (X) :
    X ∈ L ↔ MaxClique V F X := by
  constructor
  · intro hx
    obtain ⟨xs,xn⟩ := c.shell.size X hx
    refine ⟨xs,xn,c.inside X hx,?_⟩
    intro Y ys xy yp
    obtain ⟨Z,hz,yz⟩ := c.large Y ys (xn.trans (card_le_card xy)) yp
    have xz := Subset.trans xy yz
    have eq : X = Z := by
      by_contra ne
      letI : Std.Symm (fun A B : Finset (Fin n) => (A ∩ B).card ≤ 3) :=
        ⟨fun A B h => by rwa [inter_comm]⟩
      have le := c.shell.overlap.forall hx hz ne
      rw [inter_eq_left.mpr xz] at le
      omega
    exact Subset.antisymm (by rwa [eq]) xy
  rintro ⟨xs,xn,xp,maxX⟩
  obtain ⟨Y,hy,xy⟩ := c.large X xs xn xp
  rwa [← maxX Y (c.shell.size _ hy).1 xy (c.inside _ hy)]

lemma Certificate.sharp (c : Certificate V F L) (fs : F ⊆ pairs V)
    (flat : RankClosure V (euclideanRank V) F = F) :
    Shell V 2 L ∧ (euclideanRank V F : ℤ) = (F \ covered L).card + value V L := by
  have sh := c.shell
  refine ⟨⟨sh.size,?_,sh.order⟩,le_antisymm ?_ c.cost⟩
  · refine sh.overlap.imp_of_mem ?_
    intro X Y hx hy old
    by_contra! meet
    obtain ⟨xs,xn,xp,maxX⟩ := (c.maximal X).mp hx
    obtain ⟨ys,yn⟩ := sh.size Y hy
    have yx : Y ⊆ X := by
      intro a ay
      have eq := maxX _ (insert_subset (ys ay) xs) (subset_insert _ _)
        (extend fs flat xs xp (c.inside _ hy) meet ay (ys ay))
      exact eq ▸ mem_insert_self a X
    rw [inter_eq_right.mpr yx] at old
    omega
  by_cases big : 5 ≤ V.card
  · exact shell_plus big sh fs subset_union_left
  have emp : L = [] := by
    by_contra h
    obtain ⟨s,k⟩ := sh.size _ (List.head_mem h)
    exact big (k.trans (card_le_card s))
  simp [emp,covered,value,multiplicity,rank_bound fs]

lemma add_coloop (fs : F ⊆ pairs V) (he : e ∈ F)
    (drop : euclideanRank V (F.erase e) ≠ euclideanRank V F)
    (c : Certificate V (F.erase e) L) : Certificate V F L := by
  have le := rank_inc (erase_subset e F) fs
  refine ⟨c.shell,fun X h => Subset.trans (c.inside _ h) (erase_subset _ _),?_,?_⟩
  · intro X xs xn xp
    apply c.large X xs xn
    intro p h
    refine mem_erase.mpr ⟨?_,xp h⟩
    rintro rfl
    have one : (edges (graphOf F) V \ F.erase p).card ≤ 1 := by
      rw [graph_edges fs]
      refine (card_le_card (show F \ F.erase p ⊆ {p} from ?_)).trans (by simp)
      intro f m
      simp only [mem_sdiff,mem_erase,mem_singleton] at m ⊢
      tauto
    have cl := (cliques (G := graphOf F) xs).mp (by rw [graph_edges fs]; exact xp)
    have m := CoverLift.retain_clique (by rw [graph_edges fs]; exact erase_subset _ _) one xs xn cl h
    have k := (mem_filter.mp m).2
    rw [insert_erase he] at k
    exact drop k.symm
  have sub : F \ covered L ⊆ insert e (F.erase e \ covered L) := by
    intro x h
    simp only [mem_sdiff,mem_insert,mem_erase] at h ⊢
    tauto
  have b := (card_le_card sub).trans (card_insert_le _ _)
  have := c.cost
  omega

end Rigidity.E3.Flat
