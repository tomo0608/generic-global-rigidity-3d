module

public import Rigidity.Euclidean3.FivePoints.FiveProofReduce
public import Rigidity.Euclidean3.Geometry.PairSets
public import Rigidity.Euclidean3.LocalRigidity.Maximality

@[expose] public section

/-! Complete a graph up to one free edge of the five-set, taking a
basis without disturbing the original constraints. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G H : Graph n} {S D V : Finset (Fin n)} {p q : Config n 4}
  {F B : Pairs n} {e : Fin n × Fin n} {r : PairRank n}

lemma step (m : K5Matroid V r) (fs : F ⊆ pairs V) (ev : e ∈ pairs V) :
    r (insert e F) ≤ r F + 1 := by
  have t := m.rank_step (insert_subset ev fs) (subset_insert e F)
  have s : insert e F \ F ⊆ {e} := by
    intro x h
    obtain ⟨k,u⟩ := mem_sdiff.mp h
    exact mem_singleton.mpr ((mem_insert.mp k).resolve_right u)
  have c := card_le_card s
  rw [card_singleton] at c
  omega

lemma complete (m : K5Matroid V r) (fs : F ⊆ pairs V) (ev : e ∈ pairs V)
    (free : r (insert e F) ≠ r F) :
    ∃ P ⊆ pairs V, r P = P.card ∧ P.card + 1 = r (pairs V) ∧
      F ⊆ RankClosure V r P ∧ r (insert e P) ≠ r P := by
  let T := (pairs V).powerset.filter fun A => F ⊆ A ∧ r (insert e A) ≠ r A
  have mem : F ∈ T := mem_filter.mpr ⟨mem_powerset.mpr fs,Subset.refl _,free⟩
  obtain ⟨A,t,maximal⟩ := exists_max_image T card ⟨F,mem⟩
  obtain ⟨sub,f,nz⟩ := mem_filter.mp t
  have s := mem_powerset.mp sub
  have uv := insert_subset ev s
  have inc := m.mono _ _ (subset_insert e A) uv
  have inc' := step m s ev
  have full : pairs V ⊆ RankClosure V r (insert e A) := by
    intro x hx
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra bad
    have out : x ∉ A := fun h => bad (congrArg r (insert_eq_of_mem (mem_insert_of_mem h)))
    have larger := m.mono _ _ (subset_insert x _) (insert_subset hx uv)
    have upper := step m s hx
    have u : r (insert e (insert x A)) ≠ r (insert x A) := by
      rw [insert_comm]; omega
    have k := maximal (insert x A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx s),
      Subset.trans f (subset_insert _ _),u⟩)
    rw [card_insert_of_notMem out] at k
    omega
  have eq : r (insert e A) = r (pairs V) := by
    have z := m.closure_rank uv
    have eq : RankClosure V r (insert e A) = pairs V := Subset.antisymm (filter_subset _ _) full
    rw [eq] at z
    exact z.symm
  obtain ⟨P,pa,ind,sz⟩ := m.basis s
  have pv := Subset.trans pa s
  refine ⟨P,pv,ind,by omega,?_,?_⟩
  · intro x hx
    have v := m.mono _ _ (insert_subset (f hx) pa) s
    have w := m.mono _ _ (subset_insert x P) (insert_subset (fs hx) pv)
    exact mem_filter.mpr ⟨fs hx,by omega⟩
  have a := m.submod _ s _ (insert_subset ev pv)
  have b := m.mono P _ (subset_inter pa (subset_insert e _))
    (Subset.trans (inter_subset_left (s₂ := insert e P)) s)
  rw [union_insert,union_eq_left.mpr pa] at a
  omega

lemma graph_edges (fs : F ⊆ pairs V) : edges (graphOf F) V = F := by
  ext ⟨i,j⟩
  constructor
  · intro h
    obtain ⟨k,t⟩ := mem_filter.mp h
    have lt : i < j := (mem_filter.mp k).2
    rcases (SimpleGraph.fromRel_adj _ _ _).mp t with ⟨_,m|m⟩
    · exact m
    exact (lt.asymm (mem_filter.mp (fs m)).2).elim
  intro m
  exact mem_filter.mpr ⟨fs m,(SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨(mem_filter.mp (fs m)).2.ne,.inl m⟩⟩

lemma graph_active (fs : F ⊆ pairs V) : restrict (graphOf F) V = graphOf F := by
  rw [← graphOf_edges,graph_edges fs]

lemma use_closure (hp : AlgebraicGeneric p) (fs : F ⊆ pairs V)
    (inc : edges G V ⊆ RankClosure V (euclideanRank V) F) (m : Motion (graphOf F) p q) :
    Motion (restrict G V) p q := by
  obtain ⟨x,hx⟩ := generic_exists n
  refine ⟨m.1,fun i j h => ?_⟩
  have c := inc (pair_edge h.1 h.2.1 h.2.2)
  rw [← graph_edges fs,pair_closed h.1 h.2.1 h.2.2.ne] at c
  have d := closed_lift hx c
  rw [graph_active fs] at d
  exact (fixed_iff_closed hp h.2.2.ne).mpr d q m

structure Counter (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) : Prop where
  sub : S ⊆ V
  size : S.card = 5
  aff : AffineNontrivial {q | Motion (restrict G V) p q} S p
  bad : ∀ D, ¬ CommonFour (restrict G V) univ S D

theorem Counter.basis (jt : Source.jt44) (hp : AlgebraicGeneric p) (h : Counter G V S p) :
    ∃ H : Graph n, Counter H V S p ∧ rank H V = (edges H V).card ∧
      (edges H V).card + 7 = 3 * V.card := by
  have sz := h.size
  have big : 5 ≤ V.card := sz.ge.trans (card_le_card h.sub)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have vi := h.sub hi
  have vj := h.sub hj
  have out : ¬ Closed G V i j := by
    obtain ⟨x,hx⟩ := generic_exists n
    exact fun c => all_missing (affine_missing jt hp sz h.aff) hi hj ne (closed_lift hx c)
  have ev := pair_mem vi vj ne
  have free : euclideanRank V (insert (pairOf i j) (edges G V)) ≠ euclideanRank V (edges G V) :=
    fun e => out ((pair_closed vi vj ne).mp (mem_filter.mpr ⟨ev,e⟩))
  obtain ⟨P,sub,ind,cnt,old,new⟩ := complete (euclidean_matroid V) (filter_subset _ _) ev free
  have ncl : ¬ Closed (graphOf P) V i j := by
    intro z
    have k := (pair_closed vi vj ne).mpr z
    rw [graph_edges sub] at k
    exact new (mem_filter.mp k).2
  have nt : ¬ FixedPair {q | Motion (restrict (graphOf P) V) p q} p i j := by
    obtain ⟨x,hx⟩ := generic_exists n
    exact fun f => ncl (closed_restrict hx ((fixed_iff_closed hp ne).mp f) vj)
  unfold FixedPair at nt
  push_neg at nt
  obtain ⟨q,m,z⟩ := nt
  have inc (q) (m : Motion (restrict (graphOf P) V) p q) : Motion (restrict G V) p q :=
    use_closure hp sub old (by rwa [graph_active sub] at m)
  have a : AffineNontrivial {q | Motion (restrict (graphOf P) V) p q} S p := by
    refine ⟨fun r mr => h.aff.1 _ (inc r mr),q,m,?_⟩
    rintro ⟨K,sk,f⟩
    apply z
    rw [sigma,f i hi,f j hj]
    exact skew_pair sk _ _
  refine ⟨graphOf P,⟨h.sub,sz,a,fun D d => h.bad D (reduce jt hp sz h.aff.1 inc a d)⟩,?_,?_⟩
  · rw [graph_edges sub]; exact ind
  rw [graph_edges sub]
  have k := clique_rank big (Subset.refl V) (by omega)
  omega

end Rigidity.E3.FiveProof
