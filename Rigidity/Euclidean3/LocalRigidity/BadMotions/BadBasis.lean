module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTriangle

@[expose] public section

/-! JT Lemma 5.2. Choose an independent spanning set through all closed
pairs of the marked five-set. This replaces the secondary minimization of
the number of edges and the maximization of the marked degree sum. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {V S D : Finset (Fin n)} {p q : Config n 4}
  {a b : Fin n} {F C : Pairs n}

abbrev motions (G : Graph n) (V : Finset (Fin n)) (p : Config n 4) :=
  {q | Motion (restrict G V) p q}

structure Counter (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) : Prop where
  sub : S ⊆ V
  size : S.card = 5
  bad : BadA (motions G V p) S p ∨ BadB (motions G V p) S p

structure Minimal (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4)
    : Prop extends Counter G V S p where
  ind : rank G V = (edges G V).card
  count : (edges G V).card + 7 = 3 * V.card
  saturated : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → FixedPair (motions G V p) p i j → G.Adj i j
  minimal : ∀ W : Finset (Fin n), W.card < V.card → ∀ H T, ¬ Counter H W T p

lemma triple (sz : S.card = 5) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
    (S \ {a,b}).card = 3 := by
  rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb))]
  simp [sz,ne]

lemma Counter.nontrivial (hp : AlgebraicGeneric p) (c : Counter G V S p) :
    ∃ q, Motion (restrict G V) p q ∧ ¬ TrivialOn S p q := by
  rcases c.bad with h|⟨a,ha,b,hb,ne,_,_,q,m,pinQ,nz⟩
  · exact h.1.2
  refine ⟨q,m,?_⟩
  rintro ⟨K,sk,f⟩
  exact nz ((f a ha).trans (skew_pinned sk hp (triple c.size ha hb ne)
    (fun i hi => (f i (mem_sdiff.mp hi).1).symm.trans (pinQ _ hi)) _))

lemma Counter.inherit (hp : AlgebraicGeneric p) (c : Counter G V S p)
    (inc : ∀ q, Motion (restrict H V) p q → Motion (restrict G V) p q)
    (m : Motion (restrict H V) p q) (nt : ¬ TrivialOn S p q) : Counter H V S p := by
  refine ⟨c.sub,c.size,?_⟩
  rcases c.bad with ⟨⟨aff,_⟩,i,hi,j,hj,ne,fix⟩|⟨a,ha,b,hb,ne,fix,⟨ρ,nz,rat⟩,_⟩
  · exact .inl ⟨⟨fun r mr => aff _ (inc _ mr),q,m,nt⟩,i,hi,j,hj,ne,fun r mr => fix _ (inc _ mr)⟩
  right
  let D := S \ {a,b}
  have dc := triple c.size ha hb ne
  have fi : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair (motions H V p) p i j :=
    fun i hi j hj d r mr => fix i hi j hj d _ (inc _ mr)
  obtain ⟨r,mr,pr,same⟩ := pin hp dc (a := a) (by simp) fi m
  refine ⟨a,ha,b,hb,ne,fi,⟨ρ,nz,fun z mz => rat z (inc _ mz)⟩,r,mr,pr,?_⟩
  intro z
  have zero (i) (hi : i ∈ S) : r i = 0 := by
    by_cases ia : i = a
    · rwa [ia]
    by_cases ib : i = b
    · rw [ib,rat r (inc _ mr) pr,z,smul_zero]
    exact pr i (mem_sdiff.mpr ⟨hi,by simp [ia,ib]⟩)
  exact nt (trivial_of_fixed hp (by rw [c.size]; decide) m.1
    (fun i hi j hj _ => by rw [← same,sigma,zero i hi,zero j hj]; simp))

lemma through (fs : F ⊆ pairs V) (cs : C ⊆ F) (ci : euclideanRank V C = C.card) :
    ∃ B ⊆ F, C ⊆ B ∧ euclideanRank V B = B.card ∧ B.card = euclideanRank V F := by
  let r := euclideanRank V
  let T := F.powerset.filter fun B => C ⊆ B ∧ r B = B.card
  obtain ⟨B,h,maximal⟩ := exists_max_image T card ⟨C,mem_filter.mpr
    ⟨mem_powerset.mpr cs,Subset.refl _,ci⟩⟩
  obtain ⟨m,cb,ind⟩ := mem_filter.mp h
  have bf := mem_powerset.mp m
  have bs := Subset.trans bf fs
  have rf : F ⊆ RankClosure V r B := by
    intro x hx
    refine mem_filter.mpr ⟨fs hx,?_⟩
    by_contra diff
    have out : x ∉ B := fun k => diff (congrArg r (insert_eq_of_mem k))
    have size := card_insert_of_notMem out
    have lo : r B ≤ r (insert x B) := rank_inc (subset_insert _ _) (insert_subset (fs hx) bs)
    have hi : r (insert x B) ≤ (insert x B).card := rank_bound (insert_subset (fs hx) bs)
    have k := maximal (insert x B) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx bf),Subset.trans cb (subset_insert _ _),by omega⟩)
    omega
  have lo := rank_inc bf fs
  have hi := rank_inc rf (filter_subset _ _)
  rw [(euclidean_matroid V).closure_rank bs] at hi
  exact ⟨B,bf,cb,ind,ind.symm.trans (le_antisymm lo hi)⟩

lemma Counter.basis (hp : AlgebraicGeneric p) (c : Counter G V S p) :
    ∃ H, Counter H V S p ∧ rank H V = (edges H V).card ∧
      (edges H V).card + 7 = 3 * V.card ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → FixedPair (motions H V p) p i j → H.Adj i j := by
  obtain ⟨q,m,nt⟩ := c.nontrivial hp
  obtain ⟨i,hi,j,hj,d,act⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ sigma p q i j ≠ 0 := by
    by_contra! all
    exact nt (trivial_of_fixed hp (by rw [c.size]; decide) m.1 all)
  have big := c.size.ge.trans (card_le_card c.sub)
  have vi := c.sub hi
  have vj := c.sub hj
  obtain ⟨x,hx⟩ := generic_exists n
  have out : ¬ Closed G V i j := fun z => act ((fixed_iff_closed hp d).mpr (closed_lift hx z) _ m)
  have ev := pair_mem vi vj d
  have free : euclideanRank V (insert (pairOf i j) (edges G V)) ≠ euclideanRank V (edges G V) :=
    fun e => out ((pair_closed vi vj d).mp (mem_filter.mpr ⟨ev,e⟩))
  have mat := euclidean_matroid V
  obtain ⟨P,ps,ind,cnt,old,new⟩ := complete mat (filter_subset _ _) ev free
  let F := RankClosure V (euclideanRank V) P
  have fs : F ⊆ pairs V := filter_subset _ _
  have flat : RankClosure V (euclideanRank V) F = F := mat.closure_flat ps
  have miss : pairOf i j ∉ F := fun h => new (mem_filter.mp h).2
  have strict : pairs S ∩ F ⊂ pairs S := ⟨inter_subset_left,
    fun rev => miss (mem_inter.mp (rev (pair_mem hi hj d))).2⟩
  obtain ⟨B,bf,cb,bi,bn⟩ := through fs inter_subset_right ((mat.circuit S c.sub c.size).2 _ strict)
  have bs := Subset.trans bf fs
  have cl : RankClosure V (euclideanRank V) B = F := by
    refine Subset.antisymm ?_ ?_
    · intro e he
      obtain ⟨p',eq⟩ := mem_filter.mp he
      have t := rank_submod fs (insert_subset p' bs)
      have u := rank_inc (subset_inter bf (subset_insert e B))
        (Subset.trans (inter_subset_left (s₂ := insert e B)) fs)
      rw [union_insert,union_eq_left.mpr bf] at t
      have k := rank_inc (subset_insert e F) (insert_subset p' fs)
      exact flat ▸ (show e ∈ RankClosure V (euclideanRank V) F from mem_filter.mpr ⟨p',by omega⟩)
    intro e he
    have a := rank_inc (insert_subset he bf) fs
    have b := rank_inc (subset_insert e B) (insert_subset (fs he) bs)
    exact mem_filter.mpr ⟨fs he,by omega⟩
  have eq := graph_edges bs
  have inc (q) (m : Motion (restrict (graphOf B) V) p q) : Motion (restrict G V) p q :=
    use_closure hp bs (by rw [cl]; exact old) (by rwa [graph_active bs] at m)
  have fixed {a b} (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
      (k : FixedPair (motions (graphOf B) V p) p a b) : pairOf a b ∈ F := by
    have h := (pair_closed (c.sub ha) (c.sub hb) ne).mpr
      (closed_restrict hx ((fixed_iff_closed hp ne).mp k) (c.sub hb))
    rwa [eq,cl] at h
  have nf : ¬ FixedPair (motions (graphOf B) V p) p i j := fun h => miss (fixed hi hj d h)
  unfold FixedPair at nf
  push_neg at nf
  obtain ⟨r,mr,nz⟩ := nf
  have ntr : ¬ TrivialOn S p r := by
    rintro ⟨K,sk,f⟩
    apply nz
    rw [sigma,f i hi,f j hj]
    exact skew_pair sk _ _
  refine ⟨graphOf B,c.inherit hp inc mr ntr,?_,?_,?_⟩
  · rw [eq]; exact bi
  · rw [eq]
    have rF : euclideanRank V F = euclideanRank V P := mat.closure_rank ps
    have full := clique_rank big (Subset.refl V) (by omega)
    omega
  intro a ha b hb ne h
  have k := cb (mem_inter.mpr ⟨pair_mem ha hb ne,fixed ha hb ne h⟩)
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨ne,?_⟩
  rcases le_total a b with l|l
  · exact .inl (by simpa [pairOf,min_eq_left l,max_eq_right l] using k)
  exact .inr (by simpa [pairOf,min_eq_right l,max_eq_left l] using k)

theorem minimal_exists (hp : AlgebraicGeneric p) (c : Counter G V S p) :
    ∃ H W T, Minimal H W T p := by
  let A := (univ : Finset (Finset (Fin n))).filter fun W => ∃ H T, Counter H W T p
  obtain ⟨W,h,small⟩ := exists_min_image A card ⟨V,mem_filter.mpr ⟨mem_univ _,G,S,c⟩⟩
  obtain ⟨J,T,k⟩ := (mem_filter.mp h).2
  obtain ⟨H,d,i,b,f⟩ := k.basis hp
  exact ⟨H,W,T,d,i,b,f,fun U less L Z e =>
    not_lt_of_ge (small U (mem_filter.mpr ⟨mem_univ _,L,Z,e⟩)) less⟩

end Rigidity.E3.Bad
