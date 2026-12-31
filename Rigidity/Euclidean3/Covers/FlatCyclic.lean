module

public import Rigidity.Euclidean3.Covers.FlatSimplicial

@[expose] public section

/-! The only use of the sequence characterization. For an edge that is
not a coloop, take a basis avoiding it. A violating sequence for the basis
plus this edge is tight on the basis, so all its pairs belong to the flat. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Flat
variable {n : ℕ} {G : Graph n} {V X : Finset (Fin n)} {D F : Pairs n} {e : Fin n × Fin n}

lemma graph_edges (fs : F ⊆ pairs V) : edges (graphOf F) V = F := by
  ext p
  constructor
  · intro m
    obtain ⟨q,adj⟩ := mem_filter.mp m
    obtain ⟨k,lt⟩ := mem_filter.mp q
    obtain ⟨i,j⟩ := mem_product.mp k
    exact edge_of_pairs fs ⟨p,lt,i,j,adj⟩
  intro m
  exact mem_filter.mpr ⟨fs m,(asEdge fs ⟨p,m⟩).property.2.2.2⟩

lemma cliques (xs : X ⊆ V) : pairs X ⊆ edges G V ↔ Clique G X := by
  refine ⟨?_,CoverLift.clique_pairs xs⟩
  intro inc i hi j hj neq
  have adj := (mem_filter.mp (inc (pair_mem hi hj neq))).2
  rcases le_total i j with l|l
  · simpa [pairOf,min_eq_left l,max_eq_right l] using adj
  apply SimpleGraph.Adj.symm
  simpa [pairOf,min_eq_right l,max_eq_left l] using adj

lemma inside_flat (fs : F ⊆ pairs V) (flat : RankClosure V (euclideanRank V) F = F)
    (ds : D ⊆ F) (m : e ∈ RankClosure V (euclideanRank V) D) : e ∈ F := by
  obtain ⟨p,eq⟩ := mem_filter.mp m
  have h := rank_submod fs (insert_subset p (Subset.trans ds fs))
  have le := rank_inc (subset_inter ds (subset_insert _ _))
    (Subset.trans (inter_subset_left (s₂ := insert e D)) fs)
  rw [union_insert,union_eq_left.mpr ds] at h
  have inc := rank_inc (subset_insert e F) (insert_subset p fs)
  exact flat ▸ (show e ∈ RankClosure V (euclideanRank V) F from mem_filter.mpr ⟨p,by omega⟩)

lemma cyclic_edge (seq : SequenceSufficiency) (fs : F ⊆ pairs V)
    (flat : RankClosure V (euclideanRank V) F = F) (he : e ∈ F)
    (eq : euclideanRank V (F.erase e) = euclideanRank V F) :
    ∃ X ⊆ V, X.card = 5 ∧ pairs X ⊆ F ∧ e ∈ pairs X := by
  have m := euclidean_matroid V
  obtain ⟨B,bs,ind,bn⟩ := m.basis (Subset.trans (erase_subset e F) fs)
  have bf := Subset.trans bs (erase_subset _ _)
  have bv := Subset.trans bf fs
  have out : e ∉ B := fun h => (mem_erase.mp (bs h)).1 rfl
  have fail : ¬ SequenceTest V (insert e B) := by
    intro test
    have k := seq V _ (insert_subset (fs he) bv) test
    rw [card_insert_of_notMem out] at k
    have inc := rank_inc (insert_subset he bf) fs
    omega
  unfold SequenceTest at fail
  push_neg at fail
  obtain ⟨L,pr,bad⟩ := fail
  have good := sequence_necessary m bv ind L pr
  have hit : e ∈ covered L := by
    by_contra no
    have s : covered L \ B ⊆ covered L \ insert e B := by
      intro x h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨a,fun c => b ((mem_insert.mp c).resolve_left fun t => no (t ▸ a))⟩
    exact not_le_of_gt bad (good.trans (card_le_card s))
  have ed := mem_sdiff.mpr ⟨hit,out⟩
  have del : covered L \ insert e B = (covered L \ B).erase e := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [del,card_erase_of_mem ed] at bad
  obtain ⟨cs,cost⟩ := sequence_bound m pr
  have sm := rank_submod cs bv
  have step := m.rank_step bv (show covered L ∩ B ⊆ B from inter_subset_right)
  have cnt := card_sdiff_add_card_eq_card (show covered L ∩ B ⊆ B from inter_subset_right)
  have part := card_sdiff_add_card_inter (covered L) B
  have sub : covered L ⊆ F := by
    intro x h
    have inc := rank_inc (insert_subset (mem_union_left _ h) (show B ⊆ covered L ∪ B
      from subset_union_right)) (union_subset cs bv)
    have lo := rank_inc (subset_insert x B) (insert_subset (cs h) bv)
    exact inside_flat fs flat bf (mem_filter.mpr ⟨cs h,by omega⟩)
  obtain ⟨X,hX,xe⟩ := mem_biUnion.mp hit
  obtain ⟨A,C,l⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hX)
  obtain ⟨xs,xn,_⟩ := pr A X C l
  exact ⟨X,xs,xn,fun _ h => sub (mem_biUnion.mpr ⟨X,hX,h⟩),xe⟩

theorem rich_of_cyclic (seq : SequenceSufficiency)
    (flat : RankClosure V (euclideanRank V) (edges G V) = edges G V)
    (cyc : ∀ e ∈ edges G V, euclideanRank V ((edges G V).erase e) = euclideanRank V (edges G V)) :
    Rich G V := by
  intro i hi j hj adj
  have m := pair_edge hi hj adj
  obtain ⟨X,xs,xn,p,h⟩ := cyclic_edge seq (filter_subset _ _) flat m (cyc _ m)
  refine ⟨X,xs,xn,(cliques xs).mp p,?_⟩
  have k := mem_product.mp (mem_filter.mp h).1
  rcases le_total i j with l|l
  · simpa [pairOf,min_eq_left l,max_eq_right l] using k
  simpa [pairOf,min_eq_right l,max_eq_left l] using k.symm

lemma coloop_flat (fs : F ⊆ pairs V) (flat : RankClosure V (euclideanRank V) F = F)
    (he : e ∈ F) (drop : euclideanRank V (F.erase e) ≠ euclideanRank V F) :
    RankClosure V (euclideanRank V) (F.erase e) = F.erase e := by
  have ds := erase_subset e F
  refine Subset.antisymm ?_ ((euclidean_matroid V).closure_sub (Subset.trans ds fs))
  intro x h
  refine mem_erase.mpr ⟨?_,inside_flat fs flat ds h⟩
  rintro rfl
  have k := (mem_filter.mp h).2
  rw [insert_erase he] at k
  exact drop k.symm

lemma vertex_flat (fs : F ⊆ pairs V) (flat : RankClosure V (euclideanRank V) F = F)
    {v} (hv : v ∈ V) (sz : 5 ≤ V.card) :
    RankClosure V (euclideanRank V) (F ∩ pairs (V.erase v)) = F ∩ pairs (V.erase v) := by
  let D := F ∩ pairs (V.erase v)
  have ds : D ⊆ F := inter_subset_left
  refine Subset.antisymm ?_ ((euclidean_matroid V).closure_sub (Subset.trans ds fs))
  rintro ⟨i,j⟩ h
  have m := inside_flat fs flat ds h
  refine mem_inter.mpr ⟨m,?_⟩
  by_contra out
  obtain ⟨p,eq⟩ := mem_filter.mp h
  obtain ⟨ij,lt⟩ := mem_filter.mp p
  obtain ⟨iv,jv⟩ := mem_product.mp ij
  have sub : ({i,j} : Finset (Fin n)).erase v ⊆ V.erase v :=
    erase_subset_erase _ (insert_subset iv (singleton_subset_iff.mpr jv))
  have bound := (card_le_card (erase_subset v ({i,j} : Finset (Fin n)))).trans card_le_two
  obtain ⟨T,t,ts,tn⟩ := exists_subsuperset_card_eq sub (by omega : _ ≤ 3)
    (by rw [card_erase_of_mem hv]; omega)
  have inc : ({i,j} : Finset (Fin n)) ⊆ insert v T :=
    (erase_subset_iff_of_mem (mem_insert_self v T)).mp (Subset.trans t (subset_insert _ _))
  have ins : (i,j) ∈ pairs (insert v T) := mem_filter.mpr ⟨mem_product.mpr
    ⟨inc (by simp),inc (by simp)⟩,lt⟩
  have le := triangle_extension sz hv ts tn (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ins,out⟩))
    (show D ⊆ pairs (V.erase v) from inter_subset_right)
  rw [card_singleton,show D ∪ {(i,j)} = insert (i,j) D by ext; simp [or_comm]] at le
  change euclideanRank V (insert (i,j) D) = euclideanRank V D at eq
  omega

end Rigidity.E3.Flat
