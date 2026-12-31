module

public import Rigidity.Euclidean3.Complexity.RankQueries

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Queries
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)}

/- The optimized algorithm only needs to retest edges in four-point
boundaries. The rank comparison below works for both G and G-e. -/
variable {v i j : Fin n}

lemma liftRank {H L : Graph n} (hv : v ∈ V) (big : 6 ≤ V.card)
    (deg : 4 ≤ (nbr G V v).card) (rig : Rigid H V) (sub : H ≤ G)
    (old : ∀ a ∈ V.erase v, ∀ b ∈ V.erase v, H.Adj a b → L.Adj a b)
    (complete : Clique L (nbr G V v)) : Rigid L (V.erase v) := by
  let W := nbr G V v
  let U := V.erase v
  have us : U ⊆ V := erase_subset _ _
  have ws : W ⊆ U := nbr_subset
  have sz : U.card = V.card - 1 := card_erase_of_mem hv
  have xs := insert_subset hv (Subset.trans ws us)
  have vn : v ∉ W := fun h => (mem_erase.mp (ws h)).1 rfl
  have cn : (insert v W).card = W.card + 1 := card_insert_of_notMem vn
  have wn : 4 ≤ W.card := deg
  have vs : 5 ≤ V.card := by omega
  have es : edges L U ⊆ pairs V := Subset.trans (filter_subset _ _) (pairs_mono us)
  have h : edges H V ⊆ edges L U ∪ pairs (insert v W) := by
    rintro ⟨a,b⟩ m
    obtain ⟨k,e⟩ := mem_filter.mp m
    obtain ⟨p,l⟩ := mem_filter.mp k
    obtain ⟨ha,hb⟩ := mem_product.mp p
    change H.Adj a b at e
    by_cases av : a = v
    · subst a
      exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_self _ _,
        mem_insert_of_mem (mem_filter.mpr ⟨hb,sub e⟩)⟩,l⟩)
    by_cases bv : b = v
    · subst b
      exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_of_mem (mem_filter.mpr ⟨ha,sub e.symm⟩),mem_insert_self _ _⟩,l⟩)
    have ma := mem_erase.mpr ⟨av,ha⟩
    have mb := mem_erase.mpr ⟨bv,hb⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ma,mb⟩,l⟩,
      old a ma b mb e⟩)
  have isub : pairs W ⊆ edges L U ∩ pairs (insert v W) := by
    rintro ⟨a,b⟩ m
    obtain ⟨p,l⟩ := mem_filter.mp m
    obtain ⟨ha,hb⟩ := mem_product.mp p
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨pairs_mono ws m,complete a ha b hb l.ne⟩,
      pairs_mono (subset_insert _ _) m⟩
  have lo := rank_inc h (union_subset es (pairs_mono xs))
  have mid := rank_inc isub (Subset.trans inter_subset_left es)
  have sm := (euclidean_matroid V).submod _ es _ (pairs_mono xs)
  have hi := rank_inc (show edges L U ⊆ pairs U from filter_subset _ _) (pairs_mono us)
  rw [euclideanRank_edges,rig.2] at lo
  rw [clique_rank vs (Subset.trans ws us) wn] at mid
  rw [rank_inside us,clique_rank vs xs (by omega)] at sm
  rw [rank_inside us,clique_rank vs us (by omega)] at hi
  change 3 ≤ U.card ∧ rank L U = 3 * U.card - 6
  constructor <;> omega


set_option maxHeartbeats 600000 in
lemma retest (hv : v ∈ V) (big : 6 ≤ V.card)
    (hc : Conn G V 4) (hr : RR G V) :
    RR (fill G {v}) (V.erase v) ↔
      ((nbr G V v).card = 4 → ∀ e ∈ pairs (nbr G V v),
        Rigid (dropEdge (fill G {v}) e.1 e.2) (V.erase v)) := by
  let T := fill G {v}
  let U := V.erase v
  let W := nbr G V v
  have ws : W ⊆ U := nbr_subset
  have deg : 4 ≤ W.card := hc.degree hv
  have cl : Clique T W := fun a ha b hb ne =>
    ⟨ne,.join (mem_singleton_self v) (.edge (mem_filter.mp ha).2.symm)
      (.edge (mem_filter.mp hb).2)⟩
  have rt : Rigid T U := liftRank hv big deg hr.1 le_rfl
    (fun _ _ _ _ e => ⟨e.ne,.edge e⟩) cl
  constructor
  · intro r _ e m
    obtain ⟨p,l⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_product.mp p
    exact r.2 _ (ws a) _ (ws b) (cl _ a _ b l.ne)
  intro tests
  have ordered (a : Fin n) (ha : a ∈ U) (b : Fin n) (hb : b ∈ U)
      (e : T.Adj a b) (lt : a < b) : Rigid (dropEdge T a b) U := by
    by_cases both : a ∈ W ∧ b ∈ W
    · have m : (a,b) ∈ pairs W := mem_filter.mpr ⟨mem_product.mpr both,lt⟩
      by_cases four : W.card = 4
      · exact tests four (a,b) m
      obtain ⟨Y,sy,ys,yn⟩ := exists_subsuperset_card_eq
        (insert_subset both.1 (singleton_subset_iff.mpr both.2) : ({a,b} : Finset (Fin n)) ⊆ W)
        (by simp [lt.ne] : (#({a,b} : Finset (Fin n))) ≤ 5) (by omega : 5 ≤ W.card)
      have ym : (a,b) ∈ pairs Y := mem_filter.mpr ⟨mem_product.mpr
        ⟨sy (by simp),sy (by simp)⟩,lt⟩
      have em : (a,b) ∈ edges T U := mem_filter.mpr ⟨pairs_mono ws m,e⟩
      have all : pairs Y ⊆ edges T U := by
        intro x mx
        obtain ⟨p,l⟩ := mem_filter.mp mx
        obtain ⟨i,j⟩ := mem_product.mp p
        exact mem_filter.mpr ⟨pairs_mono (Subset.trans ys ws) mx,cl _ (ys i) _ (ys j) l.ne⟩
      have s : edges T U ⊆ pairs U := filter_subset _ _
      have small : edges T U \ {(a,b)} ⊆ pairs U := Subset.trans sdiff_subset s
      have rem : (pairs Y).erase (a,b) ⊆ edges T U \ {(a,b)} := by
        intro x hx
        obtain ⟨ne,k⟩ := mem_erase.mp hx
        exact mem_sdiff.mpr ⟨all k,fun h => ne (mem_singleton.mp h)⟩
      have lo := (euclidean_matroid U).add_complete small (Subset.trans ys ws) yn _ ym rem
      have eq : insert (a,b) (edges T U \ {(a,b)}) = edges T U := by
        rw [sdiff_singleton_eq_erase,insert_erase em]
      rw [eq,euclideanRank_edges] at lo
      refine ⟨rt.1,?_⟩
      have hi := rank_inc (sdiff_subset (t := {(a,b)})) s
      rw [euclideanRank_edges] at hi
      exact (rank_drop T U _ em).symm.trans ((le_antisymm hi lo).trans rt.2)
    have old : G.Adj a b := by
      rcases via_single e.2 with h|h|⟨x,y⟩
      · exact (lt.ne h).elim
      · exact h
      exact (both ⟨mem_filter.mpr ⟨(mem_erase.mp ha).2,x.symm⟩,
        mem_filter.mpr ⟨(mem_erase.mp hb).2,y⟩⟩).elim
    refine liftRank hv big deg (hr.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 old)
      (fun _ _ z => (SimpleGraph.deleteEdges_adj.mp z).1) ?_ ?_
    · intro i _ j _ z
      obtain ⟨x,y⟩ := SimpleGraph.deleteEdges_adj.mp z
      exact SimpleGraph.deleteEdges_adj.mpr ⟨⟨x.ne,.edge x⟩,y⟩
    intro i hi j hj ne
    refine SimpleGraph.deleteEdges_adj.mpr ⟨cl i hi j hj ne,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact both ⟨hi,hj⟩
    · exact both ⟨hj,hi⟩
  refine ⟨rt,?_⟩
  intro a ha b hb e
  rcases lt_or_gt_of_ne e.ne with h|h
  · exact ordered _ ha _ hb e h
  have eq : dropEdge T a b = dropEdge T b a := by unfold dropEdge; rw [Sym2.eq_swap]
  change Rigid (dropEdge T a b) U
  rw [eq]
  exact ordered _ hb _ ha e.symm h


/-- Count a transcript of eliminations by the successive neighbourhoods.
The vertex tests use at most n calls per step, including inactive labels
if padded. No assumptions on the oracle answers are needed for this count. -/
def retests (W : Finset (Fin n)) := if W.card = 4 then (pairs W).card else 0

lemma six_calls (W : Finset (Fin n)) : retests W ≤ 6 := by
  unfold retests
  split
  · rename_i h
    have k := pairs_twice W
    rw [h] at k
    omega
  exact Nat.zero_le _

theorem transcript_bound (L : List (Finset (Fin n))) (h : L.length ≤ n) :
    1 + (pairs (univ : Finset (Fin n))).card + (L.map fun W => n + retests W).sum ≤
      1 + n * (n - 1) / 2 + n * (n + 6) := by
  have k := pairs_twice (univ : Finset (Fin n))
  simp only [card_univ,Fintype.card_fin] at k
  have t : (L.map fun W => n + retests W).sum ≤ L.length * (n + 6) := by
    clear h
    induction L with
    | nil => simp
    | cons W L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have z := six_calls W
      omega
  have b := Nat.mul_le_mul_right (n + 6) h
  have eq : n * (n - 1) = n * n - n := by rw [Nat.mul_sub,Nat.mul_one]
  omega

end Rigidity.E3.Queries
