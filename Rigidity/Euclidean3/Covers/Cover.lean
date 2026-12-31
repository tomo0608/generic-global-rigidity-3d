module

public import Rigidity.Euclidean3.Elimination.Criteria

@[expose] public section

/-! Section 11. Every unordered pair is stored once, smaller label first.
The hinge penalty includes pairs that are absent from the input graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V X Y : Finset (Fin n)}

abbrev Pairs (n : ℕ) := Finset (Fin n × Fin n)
abbrev Blocks (n : ℕ) := List (Finset (Fin n))

def pairs (V : Finset (Fin n)) : Pairs n :=
  (V ×ˢ V).filter fun e => e.1 < e.2

def edges (G : Graph n) (V : Finset (Fin n)) : Pairs n :=
  (pairs V).filter fun e => G.Adj e.1 e.2

def cross (A B : Finset (Fin n)) : Pairs n :=
  (pairs (A ∪ B)).filter fun e =>
    (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)

def vertices (L : Blocks n) := L.toFinset.biUnion id
def covered (L : Blocks n) : Pairs n := L.toFinset.biUnion pairs

structure Shell (V : Finset (Fin n)) (thin : ℕ) (L : Blocks n) : Prop where
  size : ∀ X ∈ L, X ⊆ V ∧ 5 ≤ X.card
  overlap : L.Pairwise (fun A B => (A ∩ B).card ≤ thin)
  order : ∀ A X B, L = A ++ X :: B → (X ∩ vertices A).card ≤ 4

def multiplicity (L : Blocks n) (e : Fin n × Fin n) :=
  (L.filter fun X => decide (e ∈ pairs X)).length

def capacity (X : Finset (Fin n)) : ℤ := 3 * (X.card : ℤ) - 6

def value (V : Finset (Fin n)) (L : Blocks n) : ℤ :=
  (L.map capacity).sum - ∑ e ∈ pairs V, ((multiplicity L e - 1 : ℕ) : ℤ)

def Covers (G : Graph n) (V : Finset (Fin n)) (F : Pairs n) (L : Blocks n) : Prop :=
  F ⊆ edges G V ∧ edges G V \ F ⊆ covered L

def CoverTest (G : Graph n) (V : Finset (Fin n)) : Prop :=
  ∀ (F : Pairs n) (L : Blocks n), Shell V 3 L → Covers G V F L →
    capacity V ≤ F.card + value V L ∧
    (F.card + value V L = capacity V → F = ∅ ∧ L = [V])

/-- Theorem 19, with the same minimum block size as survey Lemma 4.8. -/
def Statement.coverCriterion : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → ¬ K55 G V →
    (GGR G V ↔ CoverTest G V)

def TightObstruction (G : Graph n) (V : Finset (Fin n)) : Prop :=
  ∃ L : Blocks n, 2 ≤ L.length ∧ Shell V 3 L ∧
    edges G V ⊆ covered L ∧ value V L = capacity V

lemma adj_in_cover {L : Blocks n} (cov : edges G V ⊆ covered L)
    {a b : Fin n} (ha : a ∈ V) (hb : b ∈ V) (e : G.Adj a b) :
    ∃ X ∈ L, a ∈ X ∧ b ∈ X := by
  have f : ∀ i ∈ V, ∀ j ∈ V, i < j → G.Adj i j → ∃ X ∈ L, i ∈ X ∧ j ∈ X := by
    intro i hi j hj lt adj
    have mem : (i,j) ∈ edges G V :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩,lt⟩,adj⟩
    obtain ⟨X,hx,h⟩ := mem_biUnion.mp (cov mem)
    exact ⟨X, List.mem_toFinset.mp hx, mem_product.mp (mem_filter.mp h).1⟩
  rcases lt_or_gt_of_ne e.ne with l | l
  · exact f a ha b hb l e
  obtain ⟨X,x,y,z⟩ := f b hb a ha l e.symm
  exact ⟨X,x,z,y⟩

lemma Via.stays {D S : Finset (Fin n)} {a b : Fin n}
    (path : Via G S a b) (ha : a ∈ S) (hb : b ∈ S) (start : a ∈ D)
    (closed : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → i ∈ D → j ∈ D) : b ∈ D := by
  induction path with
  | refl => exact start
  | edge e => exact closed _ ha _ hb e start
  | join hk _ _ l r => exact r hk hb (l ha hk start)

/-- A nontrivial shellable cover of every edge already forces a small separator. -/
theorem no_many_blocks (hc : Conn G V 5) (L : Blocks n)
    (sh : Shell V 3 L) (cov : edges G V ⊆ covered L) : L.length ≤ 1 := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton A X _ =>
    by_cases emp : A = []
    · simp [emp]
    let U := vertices A
    let S := X ∩ U
    obtain ⟨xs,xn⟩ := sh.size X (by simp)
    have ub : S.card ≤ 4 := sh.order A X [] rfl
    have ss : S ⊆ V := Subset.trans inter_subset_left xs
    have au : ∀ Y ∈ A, Y ⊆ U := fun Y hy _ hi =>
      mem_biUnion.mpr ⟨Y,List.mem_toFinset.mpr hy,hi⟩
    obtain ⟨Y,ys,yn⟩ : ∃ Y ∈ A, 5 ≤ Y.card :=
      ⟨_,List.head_mem emp,(sh.size _ (List.mem_append.mpr (.inl (List.head_mem emp)))).2⟩
    obtain ⟨a,ha,na⟩ := Finset.not_subset.mp (show ¬ X ⊆ S from
      fun h => by have := card_le_card h; omega)
    obtain ⟨b,hb,nb⟩ := Finset.not_subset.mp (show ¬ Y ⊆ S from
      fun h => by have := card_le_card h; omega)
    have aV : a ∈ V \ S := mem_sdiff.mpr ⟨xs ha,na⟩
    have bV : b ∈ V \ S := mem_sdiff.mpr
      ⟨(sh.size Y (List.mem_append.mpr (.inl ys))).1 hb, nb⟩
    have hpath := hc.2 S ss (by omega) a aV b bV
    exfalso
    apply nb
    refine mem_inter.mpr ⟨hpath.stays aV bV ha ?_,au Y ys hb⟩
    intro i hi j hj adj ix
    obtain ⟨T,ht,it,jt⟩ := adj_in_cover cov (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 adj
    rcases List.mem_append.mp ht with t | t
    · exact ((mem_sdiff.mp hi).2 (mem_inter.mpr ⟨ix,au T t it⟩)).elim
    · rwa [← List.mem_singleton.mp t]


/-- A purely local rank upper bound, separate from the global criterion. -/
def LocalCoverBound : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) (F : Pairs n) (L : Blocks n),
    5 ≤ V.card → Shell V 3 L → Covers G V F L → (rank G V : ℤ) ≤ F.card + value V L

lemma Rigid.bound (r : Rigid G V) (h : LocalCoverBound) (sz : 5 ≤ V.card)
    {L : Blocks n} {F : Pairs n} (sh : Shell V 3 L) (cov : Covers G V F L) :
    capacity V ≤ F.card + value V L := by
  have z := h G V F L sz sh cov
  rw [r.2] at z
  unfold capacity
  omega

lemma RR.no_singles (r : RR G V) (h : LocalCoverBound) (sz : 5 ≤ V.card)
    {L : Blocks n} {F : Pairs n} (sh : Shell V 3 L) (cov : Covers G V F L)
    (eq : (F.card : ℤ) + value V L = capacity V) : F = ∅ := by
  by_contra ne
  obtain ⟨⟨i,j⟩,mem⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨pair,adj⟩ := mem_filter.mp (cov.1 mem)
  obtain ⟨inV,lt⟩ := mem_filter.mp pair
  obtain ⟨hi,hj⟩ := mem_product.mp inV
  change i < j at lt
  have rest : Covers (dropEdge G i j) V (F.erase (i,j)) L := by
    constructor
    · rintro ⟨a,b⟩ he
      obtain ⟨diff,m⟩ := mem_erase.mp he
      obtain ⟨p,e⟩ := mem_filter.mp (cov.1 m)
      refine mem_filter.mpr ⟨p,SimpleGraph.deleteEdges_adj.mpr ⟨e,?_⟩⟩
      change s(a,b) ∉ ({s(i,j)} : Set _)
      intro eq'
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq') with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact diff rfl
      · exact (not_lt_of_ge lt.le) (mem_filter.mp p).2
    rintro ⟨a,b⟩ he
    obtain ⟨m,out⟩ := mem_sdiff.mp he
    obtain ⟨p,e⟩ := mem_filter.mp m
    obtain ⟨a',diff⟩ := SimpleGraph.deleteEdges_adj.mp e
    apply cov.2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨p,a'⟩,fun f => out (mem_erase.mpr ⟨?_,f⟩)⟩
    rintro h'
    cases h'
    exact diff rfl
  have upper := (r.2 i hi j hj adj).bound h sz sh rest
  rw [card_erase_of_mem mem] at upper
  have := card_pos.mpr (show F.Nonempty from ⟨_, mem⟩)
  omega

lemma value_singleton (V X : Finset (Fin n)) : value V [X] = capacity X := by
  have z : ∀ e : Fin n × Fin n, multiplicity [X] e - 1 = 0 := by
    intro e
    by_cases h : e ∈ pairs X <;> simp [multiplicity,h]
  simp [value,z]

theorem cover_iff_no_obstruction (h : LocalCoverBound) (sz : 5 ≤ V.card)
    (r : RR G V) : CoverTest G V ↔ ¬ TightObstruction G V := by
  constructor
  · rintro test ⟨L,len,sh,cov,eq⟩
    have t := (test ∅ L sh ⟨empty_subset _,by simpa⟩).2 (by simpa)
    rw [t.2] at len
    simp at len
  intro no F L sh cov
  refine ⟨r.1.bound h sz sh cov,fun eq => ?_⟩
  obtain rfl := r.no_singles h sz sh cov eq
  have cover : edges G V ⊆ covered L := by simpa using cov.2
  have val : value V L = capacity V := by simpa using eq
  refine ⟨rfl,?_⟩
  by_cases many : 2 ≤ L.length
  · exact (no ⟨L,many,sh,cover,val⟩).elim
  by_cases emp : L.length = 0
  · rw [List.eq_nil_of_length_eq_zero emp] at val
    simp [value,multiplicity,capacity] at val
    omega
  obtain ⟨X,rfl⟩ := List.length_eq_one_iff.mp (show L.length = 1 by omega)
  rw [value_singleton] at val
  unfold capacity at val
  have sx := (sh.size X (by simp)).1
  rw [eq_of_subset_of_card_le sx (by omega)]

/-- An alternative derivation of Theorem 18 via the last block of a cover. -/
theorem five_of_cover (h : LocalCoverBound) (nec : Necessity)
    (criterion : Statement.coverCriterion) : Statement.fiveConnected := by
  intro n G V hc
  have size : 5 ≤ V.card := le_of_lt hc.1
  constructor
  · intro global
    exact (nec _ _ size global).2
  rintro ⟨r,exc⟩
  apply (criterion G V size exc).mpr
  apply (cover_iff_no_obstruction h size r).mpr
  rintro ⟨L,len,sh,cov,_⟩
  have := no_many_blocks hc L sh cov
  omega

end Rigidity.E3
