module

public import Rigidity.Euclidean3.Covers.FlatShell

@[expose] public section

/-! Restore a simplicial vertex to a shell. If it has at least five
neighbours, they already form a maximal block. For four neighbours append
a block and deduct the six previously paid pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Flat
open CoverLift
variable {n : ℕ} {G : Graph n} {V X : Finset (Fin n)} {v : Fin n}
  {L M : Blocks n}

lemma star_clique (cl : Clique G (nbr G V v)) : Clique G (insert v (nbr G V v)) := by
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl|a
  · exact (mem_filter.mp ((mem_insert.mp hj).resolve_left ne.symm)).2
  rcases mem_insert.mp hj with rfl|b
  · exact (mem_filter.mp a).2.symm
  exact cl _ a _ b ne

lemma edges_fill (cl : Clique G (nbr G V v)) :
    edges (fill G {v}) (V.erase v) = edges G (V.erase v) := by
  refine Subset.antisymm ?_ (active_edges _ _ _)
  rintro ⟨i,j⟩ h
  obtain ⟨p,ne,a⟩ := mem_filter.mp h
  obtain ⟨i',j'⟩ := mem_product.mp (mem_filter.mp p).1
  refine mem_filter.mpr ⟨p,?_⟩
  rcases via_single a with eq|adj|⟨l,r⟩
  · exact (ne eq).elim
  · exact adj
  exact cl i (mem_filter.mpr ⟨mem_of_mem_erase i',l.symm⟩)
    j (mem_filter.mpr ⟨mem_of_mem_erase j',r⟩) ne

lemma restore (hv : v ∈ V) (ri : Rich G V)
    (flat : RankClosure V (euclideanRank V) (edges G V) = edges G V)
    (size : 4 ≤ (nbr G V v).card) (cl : Clique G (nbr G V v))
    (c : Certificate V (edges G (V.erase v)) L) :
    ∃ M, Certificate V (edges G V) M := by
  let N := nbr G V v
  let X := insert v N
  let U := V.erase v
  let E := edges G U
  let F := edges G V
  have ns : N ⊆ U := nbr_subset
  have us : U ⊆ V := erase_subset _ _
  have nv : v ∉ N := fun h => (mem_erase.mp (ns h)).1 rfl
  have xs : X ⊆ V := insert_subset hv (Subset.trans ns us)
  have xn : X.card = N.card + 1 := card_insert_of_notMem nv
  have xp : pairs X ⊆ F := clique_pairs xs (star_clique cl)
  have np : pairs N ⊆ E := clique_pairs ns cl
  have es : E ⊆ pairs U := filter_subset _ _
  have ef : E ⊆ F := filter_subset_filter _ (pairs_mono us)
  have fs : F ⊆ pairs V := filter_subset _ _
  have active : N.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) size)
  have step : euclideanRank V E + 3 ≤ euclideanRank V F := by
    unfold E F U
    rw [rank_inside (erase_subset _ _),euclideanRank_edges]
    exact min_drop ri hv active
  have old : Shell U 3 L :=
    ⟨fun Y h => ⟨pair_support (c.shell.size _ h).2 (Subset.trans (c.inside _ h) es),
      (c.shell.size _ h).2⟩,c.shell.overlap,c.shell.order⟩
  have maximalN (Y) (hy : Y ∈ L) (ny : N ⊆ Y) : Y = N := by
    have yu := (old.size Y hy).1
    have t : 3 ≤ (Y ∩ X).card := le_trans (by decide : 3 ≤ 4)
      (size.trans (card_le_card (subset_inter ny (subset_insert _ _))))
    have p := extend fs flat (Subset.trans yu us) (Subset.trans (c.inside _ hy) ef) xp t
      (mem_insert_self v N) hv
    have k := (cliques (insert_subset hv (Subset.trans yu us))).mp p
    refine Subset.antisymm ?_ ny
    intro i hi
    exact mem_filter.mpr ⟨us (yu hi),k v (mem_insert_self _ _) _ (mem_insert_of_mem hi)
      (mem_erase.mp (yu hi)).1.symm⟩
  have build (M : Blocks n) (sh : Shell V 3 M)
      (keep : ∀ Y ∈ L, ∃ Z ∈ M, Y ⊆ Z) (ins : X ∈ M)
      (src : ∀ Y ∈ M, Y ∈ L ∨ Y = X)
      (cost : (((E \ covered L) \ pairs N).card : ℤ) + value V M ≤ euclideanRank V E + 3) :
      Certificate V F M := by
    refine ⟨sh,?_,?_,?_⟩
    · intro Y hy
      rcases src Y hy with a|rfl
      · exact Subset.trans (c.inside Y a) ef
      exact xp
    · intro Y ys yn yp
      by_cases mem : v ∈ Y
      · have k := (cliques ys).mp yp
        refine ⟨X,ins,?_⟩
        intro i hi
        by_cases eq : i = v
        · exact mem_insert.mpr (.inl eq)
        exact mem_insert_of_mem (mem_filter.mpr ⟨ys hi,k _ mem _ hi (Ne.symm eq)⟩)
      have yu : Y ⊆ U := fun _ hi => mem_erase.mpr ⟨fun e => mem (e ▸ hi),ys hi⟩
      obtain ⟨Z,hz,yz⟩ := c.large Y ys yn (clique_pairs yu ((cliques ys).mp yp))
      obtain ⟨A,ha,za⟩ := keep Z hz
      exact ⟨A,ha,Subset.trans yz za⟩
    have add : pairs X ⊆ covered M := fun _ h => mem_biUnion.mpr ⟨X,List.mem_toFinset.mpr ins,h⟩
    have sub := uncovered (G := G) (V := V) (v := v) (cover_mono keep) add
    rw [edges_fill cl] at sub
    have k : (F \ covered M).card ≤ ((E \ covered L) \ pairs N).card := card_le_card sub
    omega
  have cost : ((E \ covered L).card : ℤ) + value V L ≤ euclideanRank V E := c.cost
  by_cases big : 5 ≤ N.card
  · obtain ⟨Y,hy,ny⟩ := c.large N (Subset.trans ns us) big np
    have m : N ∈ L := maximalN Y hy ny ▸ hy
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp m
    let M := A ++ X :: B
    refine ⟨M,build M (grow_shell hv old) ?_ (by simp [M]) ?_ ?_⟩
    · intro Z hz
      simp only [List.mem_append,List.mem_cons] at hz
      rcases hz with h|h|h
      · exact ⟨Z,by simp [M,h],Subset.refl _⟩
      · exact ⟨X,by simp [M],by rw [h]; exact subset_insert _ _⟩
      exact ⟨Z,by simp [M,h],Subset.refl _⟩
    · intro Z hz
      simp only [M,List.mem_append,List.mem_cons] at hz ⊢
      tauto
    have val : value V M ≤ value U (A ++ N :: B) + 3 := grow_cost old
    rw [← value_widen old us] at val
    have k : ((E \ covered (A ++ N :: B)) \ pairs N).card ≤ (E \ covered (A ++ N :: B)).card :=
      card_le_card sdiff_subset
    omega
  have four : N.card = 4 := le_antisymm (by omega) size
  have sub (Y) (h : Y ⊆ U) : Y ∩ X ⊆ N := by
    intro i hi
    obtain ⟨iy,ix⟩ := mem_inter.mp hi
    exact (mem_insert.mp ix).resolve_left (mem_erase.mp (h iy)).1
  have sh : Shell V 3 (L ++ [X]) := by
    refine snoc c.shell xs (by omega) ?_ ?_
    · intro Y hy
      obtain ⟨yu,yn⟩ := old.size Y hy
      have s : Y ∩ X ⊂ N := by
        refine ⟨sub Y yu,fun rev => ?_⟩
        rw [maximalN Y hy (Subset.trans rev inter_subset_left)] at yn
        omega
      have := card_lt_card s
      omega
    rw [inter_comm]
    exact (card_le_card (sub _ (vs old))).trans four.le
  refine ⟨_,build _ sh (fun Y hy => ⟨Y,by simp [hy],Subset.refl _⟩) (by simp)
    (fun Y hy => by simpa using hy) ?_⟩
  have pay : pairs N \ covered L ⊆ E \ covered L := sdiff_subset_sdiff np (Subset.refl _)
  have count := card_sdiff_add_card_eq_card pay
  have le := card_le_card (sdiff_subset_sdiff (Subset.refl (E \ covered L))
    (show pairs N \ covered L ⊆ pairs N from sdiff_subset))
  have pair := pairs_twice N
  rw [four] at pair
  have disc := card_sdiff_add_card_inter (pairs N) (covered L)
  rw [inter_comm] at disc
  have other : (covered L ∩ pairs N).card ≤ (covered L ∩ pairs X).card :=
    card_le_card (inter_subset_inter (Subset.refl _) (pairs_mono (subset_insert _ _)))
  have val := value_snoc sh
  rw [← value_widen (shell_prefix sh).1 (vs c.shell),show capacity X = 9 by
    unfold capacity; rw [xn,four]; decide] at val
  omega

end Rigidity.E3.Flat
