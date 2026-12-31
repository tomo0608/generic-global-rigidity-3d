module

public import Rigidity.Euclidean3.LocalRigidity.Maximality

@[expose] public section

/-! Expand a shellable clique cover into a proper sequence of five-sets.
Choose three vertices in each block meeting all but at most one old vertex.
Every remaining pair gives one five-set, with that pair as its new edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V X T : Finset (Fin n)} {A L : Blocks n} {F : Pairs n}

lemma ProperSequence.snoc (h : ProperSequence V L) (xs : X ⊆ V)
    (xn : X.card = 5) (new : ¬ pairs X ⊆ covered L) : ProperSequence V (L ++ [X]) := by
  intro P Y Q eq
  cases Q using List.reverseRecOn with
  | nil =>
    have len : L.length = P.length := by simpa using congrArg List.length eq
    have a := List.append_inj_left eq len
    have b : X = Y := by simpa using List.append_inj_right eq len
    subst P Y
    exact ⟨xs,xn,new⟩
  | append_singleton B Z =>
    rw [← List.cons_append,← List.append_assoc] at eq
    have len : L.length = (P ++ Y :: B).length := by have h := congrArg List.length eq; simp at h ⊢; omega
    exact h P Y B (List.append_inj_left eq len)

def cell (T : Finset (Fin n)) (e : Fin n × Fin n) := insert e.1 (insert e.2 T)

lemma cell_info {e} (ex : e ∈ pairs (X \ T)) (ts : T ⊆ X) (tn : T.card = 3) :
    cell T e ⊆ X ∧ (cell T e).card = 5 ∧ e ∈ pairs (cell T e) := by
  obtain ⟨⟨i,j⟩,lt⟩ := And.intro (mem_product.mp (mem_filter.mp ex).1) (mem_filter.mp ex).2
  obtain ⟨ix,it⟩ := mem_sdiff.mp i
  obtain ⟨jx,jt⟩ := mem_sdiff.mp j
  refine ⟨insert_subset ix (insert_subset jx ts),?_,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩,lt⟩⟩
  unfold cell
  rw [card_insert_of_notMem (by simp [lt.ne,it]),card_insert_of_notMem jt,tn]

lemma cell_private {e f} (ex : e ∈ pairs (X \ T)) (fx : f ∈ pairs (X \ T))
    (h : e ∈ pairs (cell T f)) : e = f := by
  obtain ⟨ij,lt⟩ := mem_filter.mp ex
  have lt' := (mem_filter.mp fx).2
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨i,j⟩ := mem_product.mp ij
  simp only [cell,mem_insert,(mem_sdiff.mp i).2,(mem_sdiff.mp j).2,or_false] at a b
  rcases a with a | a <;> rcases b with b | b <;> first | exact Prod.ext a b | omega

lemma build_cells (h : ProperSequence V L) (xs : X ⊆ V)
    (ts : T ⊆ X) (tn : T.card = 3) (fresh : Disjoint (pairs (X \ T)) (covered L))
    (sub : F ⊆ pairs (X \ T)) :
    ∃ P : Blocks n, ProperSequence V P ∧ P.length = L.length + F.card ∧
      covered P = covered L ∪ F.biUnion (fun e => pairs (cell T e)) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨L,h,by simp,by simp⟩
  | @insert e F out ih =>
    have fs := Subset.trans (subset_insert e F) sub
    obtain ⟨P,pp,len,cov⟩ := ih fs
    have ex := sub (mem_insert_self _ _)
    obtain ⟨cx,cn,em⟩ := cell_info ex ts tn
    have new : ¬ pairs (cell T e) ⊆ covered P := by
      intro old
      have m := old em
      rw [cov] at m
      obtain ⟨f,hf,h⟩ := mem_biUnion.mp ((mem_union.mp m).resolve_left (disjoint_left.mp fresh ex))
      exact out ((cell_private ex (fs hf) h).symm ▸ hf)
    refine ⟨P ++ [cell T e],pp.snoc (Subset.trans cx xs) cn new,?_,?_⟩
    · rw [List.length_append,len,card_insert_of_notMem out,List.length_singleton,add_assoc]
    rw [covered_snoc,cov,biUnion_insert]
    ac_rfl

lemma pair_witness {U : Finset (Fin n)} (size : 2 ≤ U.card) :
    ∃ e ∈ pairs U, {e.1,e.2} ⊆ U := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt⟩,insert_subset hi (singleton_subset_iff.mpr hj)⟩
  exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,lt⟩,insert_subset hj (singleton_subset_iff.mpr hi)⟩

lemma cells_cover (ts : T ⊆ X) (tn : T.card = 3) (xn : 5 ≤ X.card) :
    (pairs (X \ T)).biUnion (fun e => pairs (cell T e)) = pairs X := by
  refine Subset.antisymm ?_ ?_
  · intro e he
    obtain ⟨f,hf,m⟩ := mem_biUnion.mp he
    exact pairs_mono (cell_info hf ts tn).1 m
  rintro ⟨i,j⟩ he
  obtain ⟨ij,lt⟩ := mem_filter.mp he
  obtain ⟨hi,hj⟩ := mem_product.mp ij
  have sub : ({i,j} : Finset _) ⊆ X := by exact insert_subset hi (singleton_subset_iff.mpr hj)
  have dn : 2 ≤ (X \ T).card := by have := card_sdiff_add_card_eq_card ts; omega
  have two : (({i,j} : Finset _) \ T).card ≤ 2 :=
    le_trans (card_le_card sdiff_subset) (by simp [show i ≠ j from lt.ne])
  obtain ⟨U,us,ux,un⟩ := exists_subsuperset_card_eq
    (sdiff_subset_sdiff sub (Subset.refl T)) two dn
  obtain ⟨f,hf,fs⟩ := pair_witness (show 2 ≤ U.card from un.ge)
  have eq : {f.1,f.2} = U := eq_of_subset_of_card_le fs (by
    simp [un,(mem_filter.mp hf).2.ne])
  have ct : ({i,j} : Finset _) ⊆ cell T f := by
    intro k hk
    by_cases kt : k ∈ T
    · exact mem_insert_of_mem (mem_insert_of_mem kt)
    have uk := us (mem_sdiff.mpr ⟨hk,kt⟩)
    rw [← eq] at uk
    simp only [mem_insert,mem_singleton] at uk
    simp only [cell,mem_insert]
    exact uk.imp_right Or.inl
  exact mem_biUnion.mpr ⟨f,pairs_mono ux hf,pairs_mono ct
    (mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,lt⟩)⟩


lemma choose_triangle (xn : 5 ≤ X.card) (overlap : (X ∩ vertices A).card ≤ 4) :
    ∃ T ⊆ X, T.card = 3 ∧ Disjoint (pairs (X \ T)) (covered A) := by
  let U := X ∩ vertices A
  obtain ⟨T,ts,tn,small⟩ : ∃ T ⊆ X, T.card = 3 ∧ (U \ T).card ≤ 1 := by
    by_cases h : U.card ≤ 3
    · obtain ⟨T,ut,tx,tn⟩ := exists_subsuperset_card_eq
        (show U ⊆ X from inter_subset_left) h (by omega)
      exact ⟨T,tx,tn,by simp [sdiff_eq_empty_iff_subset.mpr ut]⟩
    obtain ⟨T,tu,tn⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
    have := card_sdiff_add_card_eq_card tu
    change U.card ≤ 4 at overlap
    exact ⟨T,Subset.trans tu inter_subset_left,tn,by omega⟩
  refine ⟨T,ts,tn,disjoint_left.mpr ?_⟩
  intro e m old
  obtain ⟨ij,lt⟩ := mem_filter.mp m
  obtain ⟨i,j⟩ := mem_product.mp ij
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (covered_subset old)).1
  apply not_lt_of_ge small
  exact one_lt_card.mpr ⟨e.1,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp i).1,a⟩,(mem_sdiff.mp i).2⟩,
    e.2,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp j).1,b⟩,(mem_sdiff.mp j).2⟩,lt.ne⟩

lemma triangle_count (ts : T ⊆ X) (tn : T.card = 3) (xn : 5 ≤ X.card) :
    ((pairs (X \ T)).card : ℤ) + capacity X = (pairs X).card := by
  have h := pairs_twice X
  have k := pairs_twice (X \ T)
  have le : X.card ≤ X.card * X.card := Nat.le_mul_of_pos_left _ (by omega)
  have eq := card_sdiff_add_card_eq_card ts
  have le' : (X \ T).card ≤ (X \ T).card * (X \ T).card := Nat.le_mul_of_pos_left _ (by omega)
  have z : X.card * X.card = (X \ T).card * (X \ T).card + 6 * (X \ T).card + 9 := by
    rw [← eq,tn]
    ring
  unfold capacity
  omega

theorem shell_sequence (sh : Shell V 3 A) :
    ∃ L : Blocks n, ProperSequence V L ∧ covered L = covered A ∧
      (L.length : ℤ) + value V A = (covered A).card := by
  induction A using List.reverseRecOn generalizing V with
  | nil =>
    refine ⟨[],?_,rfl,?_⟩
    · intro A X B h
      simp at h
    simp [value,covered,multiplicity]
  | append_singleton A X ih =>
    obtain ⟨sa,av⟩ := shell_prefix sh
    obtain ⟨L,prop,cov,len⟩ := ih sa
    obtain ⟨xs,xn⟩ := sh.size X (by simp)
    obtain ⟨T,ts,tn,dj⟩ := choose_triangle xn (sh.order A X [] rfl)
    have pv : ProperSequence V L := by
      intro P Y Q eq
      obtain ⟨y,n,h⟩ := prop P Y Q eq
      exact ⟨Subset.trans y av,n,h⟩
    rw [← cov] at dj
    obtain ⟨P,pp,pl,pc⟩ := build_cells pv xs ts tn dj (Subset.refl _)
    rw [cov,cells_cover ts tn xn,← covered_snoc] at pc
    refine ⟨P,pp,pc,?_⟩
    have val := value_snoc sh
    have ct := triangle_count ts tn xn
    have h := card_union_add_card_inter (covered A) (pairs X)
    rw [← covered_snoc] at h
    omega

theorem jt12_of_flats (flat : ∀ {n} (V : Finset (Fin n)), FlatFormula V (euclideanRank V)) :
    Source.jt12 := by
  apply jt12_iff.mpr
  intro n V F fs test
  have m := euclidean_matroid V
  let C := RankClosure V (euclideanRank V) F
  have sub : F ⊆ C := m.closure_sub fs
  obtain ⟨A,sh,_,eq⟩ := flat V C (filter_subset _ _) (m.closure_flat fs)
  have rankC : euclideanRank V C = euclideanRank V F := m.closure_rank fs
  rw [rankC] at eq
  have sh3 : Shell V 3 A := ⟨sh.size,sh.overlap.imp (fun h => le_trans h (by decide)),sh.order⟩
  obtain ⟨L,prop,cov,len⟩ := shell_sequence sh3
  have le := test L prop
  rw [cov] at le
  have z := card_le_card (sdiff_subset_sdiff sub (Subset.refl (covered A)))
  have a := card_sdiff_add_card_inter F (covered A)
  have b := card_sdiff_add_card_inter (covered A) F
  rw [inter_comm] at b
  exact le_antisymm (m.bound _ fs) (by omega)

theorem jt12_from_maximality (jt : Source.jt11) (cjt : Source.cjt45) (cl : Source.cjt63) :
    Source.jt12 := jt12_of_flats (flat_transfer jt cjt cl)

end Rigidity.E3
