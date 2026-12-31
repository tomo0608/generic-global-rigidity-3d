module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorDebt
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMatroid

@[expose] public section

/-! Enlarge an edge set until it spans together with the marked
clique while preserving the rank increase of that clique. Keep the
four marked spokes in a basis and count incidences on the exterior. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V S : Finset (Fin n)} {F D B : Pairs n} {o : Fin n}

namespace Saturation

lemma gap (fs : F ⊆ pairs V) (ds : D ⊆ pairs V) (sub : F ⊆ D) (ss : S ⊆ V) :
    cofactorRank (D ∪ pairs S) + cofactorRank F ≤
      cofactorRank (F ∪ pairs S) + cofactorRank D := by
  have p := union_subset fs (pairs_mono ss)
  have a := rank_submod p ds
  have b := rank_inc (subset_inter subset_union_left sub)
    (Subset.trans (inter_subset_right (s₁ := F ∪ pairs S)) ds)
  rw [union_right_comm,union_eq_right.mpr sub] at a
  omega

lemma same (ds : D ⊆ pairs V) (sub : F ⊆ D) (ss : S ⊆ V)
    (eq : cofactorRank F = cofactorRank D) :
    cofactorRank (F ∪ pairs S) = cofactorRank (D ∪ pairs S) := by
  have h := gap (Subset.trans sub ds) ds sub ss
  have k := rank_inc (union_subset_union sub (Subset.refl _)) (union_subset ds (pairs_mono ss))
  omega

lemma grow (fs : F ⊆ pairs V) (ss : S ⊆ V) :
    ∃ D ⊆ pairs V, RankClosure V cofactorRank F ⊆ D ∧
      cofactorRank (D ∪ pairs S) = cofactorRank (pairs V) ∧
      cofactorRank (D ∪ pairs S) + cofactorRank F = cofactorRank (F ∪ pairs S) + cofactorRank D := by
  let C := RankClosure V cofactorRank F
  have cs : C ⊆ pairs V := filter_subset _ _
  have mc := cofactor_matroid V
  have fc : F ⊆ C := mc.closure_sub fs
  have eq : cofactorRank C = cofactorRank F := mc.closure_rank fs
  let T := (pairs V).powerset.filter fun D => C ⊆ D ∧
    cofactorRank (D ∪ pairs S) + cofactorRank F = cofactorRank (F ∪ pairs S) + cofactorRank D
  obtain ⟨D,m,h⟩ := exists_max_image T card ⟨C,mem_filter.mpr
    ⟨mem_powerset.mpr cs,Subset.refl _,by rw [same cs fc ss eq.symm,eq]⟩⟩
  obtain ⟨k,cd,hg⟩ := mem_filter.mp m
  have ds := mem_powerset.mp k
  have ps := union_subset ds (pairs_mono ss)
  refine ⟨D,ds,cd,?_,hg⟩
  have cl : pairs V ⊆ RankClosure V cofactorRank (D ∪ pairs S) := by
    intro e he
    refine mem_filter.mpr ⟨he,?_⟩
    by_contra ne
    have out : e ∉ D := fun x => ne (congrArg cofactorRank (insert_eq_of_mem (mem_union_left _ x)))
    have a := rank_inc (subset_insert e _) (insert_subset he ps)
    have b := mc.rank_step (insert_subset he ds) (subset_insert e D)
    have card := card_sdiff_add_card_eq_card (subset_insert e D)
    rw [card_insert_of_notMem out] at card
    have c := gap ds (insert_subset he ds) (subset_insert e D) ss
    rw [insert_union] at c
    have bad := h (insert e D) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he ds),
      Subset.trans cd (subset_insert _ _),by rw [insert_union]; omega⟩)
    rw [card_insert_of_notMem out] at bad
    omega
  have a := rank_inc cl (filter_subset _ _)
  rw [mc.closure_rank ps] at a
  exact le_antisymm (rank_inc ps (Subset.refl _)) a

lemma through (fs : F ⊆ pairs V) (ds : D ⊆ F) (di : cofactorRank D = D.card) :
    ∃ B ⊆ F, D ⊆ B ∧ cofactorRank B = B.card ∧ B.card = cofactorRank F := by
  let T := F.powerset.filter fun B => D ⊆ B ∧ cofactorRank B = B.card
  obtain ⟨B,h,maximal⟩ := exists_max_image T card ⟨D,mem_filter.mpr
    ⟨mem_powerset.mpr ds,Subset.refl _,di⟩⟩
  obtain ⟨m,cb,ind⟩ := mem_filter.mp h
  have bf := mem_powerset.mp m
  have bs := Subset.trans bf fs
  have rf : F ⊆ RankClosure V cofactorRank B := by
    intro x hx
    refine mem_filter.mpr ⟨fs hx,?_⟩
    by_contra diff
    have out : x ∉ B := fun k => diff (congrArg cofactorRank (insert_eq_of_mem k))
    have size := card_insert_of_notMem out
    have lo := rank_inc (subset_insert x B) (insert_subset (fs hx) bs)
    have hi := rank_bound (insert x B)
    have k := maximal (insert x B) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx bf),Subset.trans cb (subset_insert _ _),by omega⟩)
    omega
  have lo := rank_inc bf fs
  have hi := rank_inc rf (filter_subset _ _)
  rw [(cofactor_matroid V).closure_rank bs] at hi
  exact ⟨B,bf,cb,ind,ind.symm.trans (le_antisymm lo hi)⟩

lemma spokes (fs : F ⊆ pairs V) (ss : S ⊆ V) (sz : S.card = 5) (ho : o ∈ S)
    (cent : ∀ i ∈ S, ∀ e ∈ pairs {o,i}, cofactorRank (insert e F) = cofactorRank F)
    (live : ∀ e ∈ pairs (S.erase o), cofactorRank F < cofactorRank (insert e F))
    (ds : D ⊆ pairs V) (cd : RankClosure V cofactorRank F ⊆ D)
    (hg : cofactorRank (D ∪ pairs S) + cofactorRank F =
      cofactorRank (F ∪ pairs S) + cofactorRank D) :
    (pairs S ∩ D).card = 4 := by
  have fd := Subset.trans ((cofactor_matroid V).closure_sub fs) cd
  have eq : pairs S ∩ D = pairs S \ pairs (S.erase o) := by
    ext ⟨i,j⟩
    constructor
    · intro m
      obtain ⟨h,k⟩ := mem_inter.mp m
      refine mem_sdiff.mpr ⟨h,fun e => ?_⟩
      have a := live _ e
      have b := gap (insert_subset (pairs_mono ss h) fs) ds (insert_subset k fd) ss
      rw [insert_union,insert_eq_of_mem (mem_union_right _ h)] at b
      omega
    intro m
    obtain ⟨h,k⟩ := mem_sdiff.mp m
    refine mem_inter.mpr ⟨h,cd (mem_filter.mpr ⟨pairs_mono ss h,?_⟩)⟩
    obtain ⟨hm,l⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp hm
    by_cases io : i = o
    · subst i
      exact cent j b _ (mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,l⟩)
    by_cases jo : j = o
    · subst j
      exact cent i a _ (mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,l⟩)
    exact (k (mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨io,a⟩,mem_erase.mpr ⟨jo,b⟩⟩,l⟩)).elim
  have a := pairs_twice S
  have b := pairs_twice (S.erase o)
  rw [sz] at a
  rw [card_erase_of_mem ho,sz] at b
  rw [eq,card_sdiff_of_subset (pairs_mono (erase_subset _ _))]
  omega

lemma prepare (fs : F ⊆ pairs V) (ss : S ⊆ V) (sz : S.card = 5) (ho : o ∈ S)
    (cent : ∀ i ∈ S, ∀ e ∈ pairs {o,i}, cofactorRank (insert e F) = cofactorRank F)
    (live : ∀ e ∈ pairs (S.erase o), cofactorRank F < cofactorRank (insert e F)) :
    ∃ G : Graph n, cofactorRank (edges G V) = (edges G V).card ∧
      cofactorRank (F ∪ edges G V) = cofactorRank (edges G V) ∧
      cofactorRank (edges G V ∪ pairs S) + cofactorRank F =
        cofactorRank (F ∪ pairs S) + cofactorRank (edges G V) ∧
      cofactorRank (edges G V ∪ pairs S) = cofactorRank (pairs V) ∧ (edges G S).card = 4 ∧
      ∀ i ∈ S, pairs {o,i} ⊆ edges G S := by
  obtain ⟨D,ds,cd,full,hg⟩ := grow fs ss
  have count := spokes fs ss sz ho cent live ds cd hg
  have sp : pairs S ∩ D ⊂ pairs S := by
    have a := pairs_twice S
    rw [sz] at a
    exact ⟨inter_subset_left,fun h => by have := card_le_card h; omega⟩
  obtain ⟨B,bd,cb,bi,bn⟩ := through ds inter_subset_right (k5_independent ss sz sp)
  have bv := Subset.trans bd ds
  have fd := Subset.trans ((cofactor_matroid V).closure_sub fs) cd
  have rb := bi.trans bn
  have eq := same ds bd ss rb
  have old : cofactorRank (F ∪ B) = cofactorRank B := by
    have k := rank_inc (union_subset fd bd) ds
    have j := rank_inc (subset_union_right (s₁ := F)) (union_subset fs bv)
    omega
  have inside : edges (graphOf B) S = pairs S ∩ D := by
    have u : edges (graphOf B) S = pairs S ∩ edges (graphOf B) V := by
      ext e
      simp only [edges,mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.1,pairs_mono ss h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [u,Flat.graph_edges bv]
    exact Subset.antisymm (inter_subset_inter (Subset.refl _) bd) (subset_inter inter_subset_left cb)
  refine ⟨graphOf B,?_⟩
  rw [Flat.graph_edges bv,inside]
  refine ⟨bi,old,by rw [eq,rb]; exact hg,eq.trans full,count,?_⟩
  intro i hi e he
  have u := pairs_mono (insert_subset ho (singleton_subset_iff.mpr hi)) he
  exact mem_inter.mpr ⟨u,cd (mem_filter.mpr ⟨pairs_mono ss u,cent i hi e he⟩)⟩

lemma exterior_bound {G : Graph n} {T : Finset (Fin n)} (tv : T ⊆ V) (big : 2 ≤ T.card)
    (ind : cofactorRank (edges G V) = (edges G V).card) :
    (edges G T).card + 5 ≤ 3 * T.card := by
  have ts : edges G T ⊆ edges G V := filter_subset_filter _ (pairs_mono tv)
  by_cases eq : T.card = 2
  · have h := pairs_twice T
    rw [eq] at h ⊢
    have a : (edges G T).card ≤ (pairs T).card := card_le_card (filter_subset _ _)
    omega
  have h := (cofactor_matroid V).rank_step (show edges G V ⊆ pairs V from filter_subset _ _) ts
  have a := rank_inc (show edges G T ⊆ pairs T from filter_subset _ _) (pairs_mono tv)
  have l := clique_upper (show 3 ≤ T.card by omega)
  have b := card_sdiff_add_card_eq_card ts
  omega

lemma exterior {G : Graph n} {k : ℕ} (ss : S ⊆ V) (sz : S.card = 5)
    (ind : cofactorRank (edges G V) = (edges G V).card) (star : (edges G S).card = 4)
    (lo : 2 ≤ k) (hi : k ≤ 4)
    (cnt : (edges G V).card + 6 + k = 3 * V.card) :
    ∃ v ∈ V \ S, (nbr G V v).card ≤ 5 := by
  by_contra! high
  have c := card_sdiff_add_card_eq_card ss
  have ne : (V \ S).Nonempty := by
    by_contra h
    have eq := Subset.antisymm ss (show V ⊆ S by
      intro i hi
      by_contra out
      exact h ⟨i,mem_sdiff.mpr ⟨hi,out⟩⟩)
    rw [eq] at sz star
    omega
  obtain ⟨v,hv⟩ := ne
  have big : 2 ≤ (V \ S).card := by
    have u : (nbr G V v).card ≤ (V.erase v).card := card_le_card nbr_subset
    rw [card_erase_of_mem (mem_sdiff.mp hv).1] at u
    have a := high _ hv
    omega
  have limit := exterior_bound (show V \ S ⊆ V from sdiff_subset) big ind
  have d := debt ss sz star lo hi cnt high
  have us : edges G S ∪ edges G (V \ S) ⊆ edges G V :=
    union_subset (filter_subset_filter _ (pairs_mono ss))
      (filter_subset_filter _ (pairs_mono sdiff_subset))
  have sc := card_sdiff_add_card_eq_card us
  have total := card_union_le (edges G S) (edges G (V \ S))
  omega

end Saturation

theorem saturate (fs : F ⊆ pairs V) (ss : S ⊆ V) (sz : S.card = 5) (ho : o ∈ S)
    (low : 2 + cofactorRank F ≤ cofactorRank (F ∪ pairs S))
    (high : cofactorRank (F ∪ pairs S) ≤ cofactorRank F + 4)
    (cent : ∀ i ∈ S, ∀ e ∈ pairs {o,i}, cofactorRank (insert e F) = cofactorRank F)
    (live : ∀ e ∈ pairs (S.erase o), cofactorRank F < cofactorRank (insert e F))
    (full : cofactorRank (pairs V) + 6 = 3 * V.card) :
    ∃ G : Graph n, cofactorRank (edges G V) = (edges G V).card ∧
      cofactorRank (F ∪ edges G V) = cofactorRank (edges G V) ∧
      cofactorRank (edges G V ∪ pairs S) + cofactorRank F =
        cofactorRank (F ∪ pairs S) + cofactorRank (edges G V) ∧
      ∃ v ∈ V \ S, (nbr G V v).card ≤ 5 := by
  obtain ⟨G,ind,old,eq,span,star,_⟩ := Saturation.prepare fs ss sz ho cent live
  let k := cofactorRank (F ∪ pairs S) - cofactorRank F
  exact ⟨G,ind,old,eq,Saturation.exterior (k := k) ss sz ind star (by omega) (by omega) (by omega)⟩

end Rigidity.E3.Cofactor
