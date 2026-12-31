module

public import Rigidity.Euclidean3.Geometry.SplitOrder

@[expose] public section

/-! Counting ranks at split vertices in both directions of an order. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Ordering
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {R : α → α → Prop} {U T A B S : Finset α}
  {P : α → Finset β} {r : Finset β → ℤ}

structure RankFn (r : Finset β → ℤ) : Prop where
  zero : r ∅ = 0
  mono : ∀ F H, F ⊆ H → r F ≤ r H
  pos : ∀ F, F.Nonempty → 0 < r F
  sub : ∀ F H, r (F ∪ H) + r (F ∩ H) ≤ r F + r H

def Atom (r : Finset β → ℤ) (F : Finset β) :=
  ∀ X Y, X.Nonempty → Y.Nonempty → X ∪ Y = F → r F < r X + r Y

omit [DecidableEq α] in
lemma RankFn.nonneg (h : RankFn r) (F) : 0 ≤ r F := by
  rcases eq_empty_or_nonempty F with e|e
  · rw [e,h.zero]
  exact (h.pos F e).le

lemma local_gain (h : RankFn r) (x : α) (a : Atom r (P x))
    (cover : P x ⊆ A.biUnion P ∪ B.biUnion P)
    (links : ∀ y, R x y → (P x ∩ P y).Nonempty)
    (m : x ∈ T ∨ Hits R x A ∧ Hits R x B) :
    r ((insert x A).biUnion P) + r ((insert x B).biUnion P) +
      (if x ∈ T then 0 else 1) ≤ r (A.biUnion P) + r (B.biUnion P) + r (P x) := by
  rw [biUnion_insert,biUnion_insert]
  have l := h.sub (P x) (A.biUnion P)
  have u := h.sub (P x) (B.biUnion P)
  have eq : P x ∩ A.biUnion P ∪ P x ∩ B.biUnion P = P x := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr cover]
  by_cases c : x ∈ T
  · have g := h.sub (P x ∩ A.biUnion P) (P x ∩ B.biUnion P)
    have w := h.nonneg (P x ∩ A.biUnion P ∩ (P x ∩ B.biUnion P))
    rw [eq] at g
    rw [if_pos c]
    omega
  have ne (H : Finset α) (e : Hits R x H) : (P x ∩ H.biUnion P).Nonempty := by
    obtain ⟨y,hy,v⟩ := e
    obtain ⟨i,hi⟩ := links _ v
    exact ⟨i,mem_inter.mpr ⟨(mem_inter.mp hi).1,mem_biUnion.mpr ⟨y,hy,(mem_inter.mp hi).2⟩⟩⟩
  obtain ⟨s,t⟩ := m.resolve_left c
  have g := a _ _ (ne _ s) (ne _ t) eq
  rw [if_neg c]
  omega

lemma Order.count (o : Order R T A S B) (h : RankFn r)
    (atom : ∀ x ∈ S, Atom r (P x))
    (links : ∀ x y, R x y → (P x ∩ P y).Nonempty)
    (cover : ∀ x ∈ S, P x ⊆ ((A ∪ S ∪ B).erase x).biUnion P) :
    r ((S ∪ A).biUnion P) + r ((S ∪ B).biUnion P) + ((S \ T).card : ℤ) ≤
      r (A.biUnion P) + r (B.biUnion P) + ∑ x ∈ S, r (P x) := by
  induction o with
  | nil => simp
  | @cons x A S B no m _ ih =>
    have k := cover x (mem_insert_self _ _)
    have g : P x ⊆ A.biUnion P ∪ (S ∪ B).biUnion P := by
      intro e he
      obtain ⟨y,my,ye⟩ := mem_biUnion.mp (k he)
      have ys : y ∈ A ∨ y ∈ S ∪ B := by
        simp only [mem_erase,mem_union,mem_insert] at my ⊢
        tauto
      exact mem_union.mpr (ys.imp (fun z => mem_biUnion.mpr ⟨y,z,ye⟩)
        (fun z => mem_biUnion.mpr ⟨y,z,ye⟩))
    have v := local_gain h x (atom x (mem_insert_self _ _)) g (links x) m
    have q := ih (fun y e => atom y (mem_insert_of_mem e)) (fun y e => by
      rw [insert_union,← union_insert]
      exact cover y (mem_insert_of_mem e))
    rw [union_insert] at q
    rw [insert_union,insert_union,sum_insert no]
    by_cases b : x ∈ T
    · rw [if_pos b] at v
      rw [insert_sdiff_of_mem _ b]
      omega
    rw [if_neg b] at v
    rw [insert_sdiff_of_notMem _ b,card_insert_of_notMem
      (show x ∉ S \ T from fun z => no (mem_sdiff.mp z).1)]
    push_cast
    omega

theorem bidirectional {n} {G : Graph n} {V : Finset (Fin n)} {f : α → Fin n}
    (pr : Projection R U f G V) (hc : Conn G V 4) (h : RankFn r)
    (atom : ∀ x ∈ U, Atom r (P x))
    (links : ∀ x y, R x y → (P x ∩ P y).Nonempty)
    (cover : ∀ x ∈ U, P x ⊆ (U.erase x).biUnion P) :
    2 * r (U.biUnion P) + V.card ≤ (∑ x ∈ U, r (P x)) + 2 := by
  obtain ⟨T,s,o,b⟩ := pr.order hc
  have d := o.count h atom links (by simpa using cover)
  simp only [empty_union,union_empty,biUnion_empty,h.zero] at d
  have c := card_sdiff_add_card_eq_card s
  omega


lemma RankFn.sum_bound (h : RankFn r) (S : Finset α) (P : α → Finset β) :
    r (S.biUnion P) ≤ ∑ x ∈ S, r (P x) := by
  induction S using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert x S out ih =>
    rw [biUnion_insert,sum_insert out]
    have s := h.sub (P x) (S.biUnion P)
    have z := h.nonneg (P x ∩ S.biUnion P)
    omega

lemma RankFn.split (h : RankFn r) (F : Finset β) :
    ∃ L : Finset (Finset β), L.biUnion id = F ∧
      (∀ X ∈ L, X.Nonempty ∧ Atom r X) ∧ ∑ X ∈ L, r X ≤ r F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases eq_empty_or_nonempty F with e|n
    · exact ⟨∅,by simp [e,h.zero]⟩
    by_cases a : Atom r F
    · exact ⟨{F},by simp [n,a]⟩
    unfold Atom at a
    push_neg at a
    obtain ⟨X,Y,nx,ny,eq,le⟩ := a
    have xs : X ⊂ F := by
      refine ⟨eq ▸ subset_union_left,fun k => ?_⟩
      have z : F = X := Subset.antisymm k (eq ▸ subset_union_left)
      have p := h.pos _ ny
      rw [z] at le
      omega
    have ys : Y ⊂ F := by
      refine ⟨eq ▸ subset_union_right,fun k => ?_⟩
      have z : F = Y := Subset.antisymm k (eq ▸ subset_union_right)
      have p := h.pos _ nx
      rw [z] at le
      omega
    obtain ⟨L,l,al,cl⟩ := ih _ xs
    obtain ⟨M,m,am,cm⟩ := ih _ ys
    refine ⟨L ∪ M,?_,fun i u => (mem_union.mp u).elim (al _) (am _),?_⟩
    · rw [← eq,← l,← m]
      ext e
      simp only [mem_biUnion,mem_union]
      aesop
    have j : (∑ x ∈ L ∪ M, r x) + ∑ x ∈ L ∩ M, r x = (∑ x ∈ L, r x) + ∑ x ∈ M, r x := sum_union_inter
    have z : 0 ≤ ∑ X ∈ L ∩ M, r X := sum_nonneg fun i _ => h.nonneg i
    omega

lemma RankFn.parts (h : RankFn r) (F : Finset β) :
    ∃ L : Finset (Finset β), L.biUnion id = F ∧ (∑ X ∈ L, r X) ≤ r F ∧
      ∀ X ∈ L, X ⊆ F ∧ X.Nonempty ∧ Atom r X ∧ r (F \ X) < r F := by
  obtain ⟨L,l,a,c⟩ := h.split F
  refine ⟨L,l,c,fun X m => ?_⟩
  have sub : X ⊆ F := fun e me => l ▸ mem_biUnion.mpr ⟨X,m,me⟩
  refine ⟨sub,(a X m).1,(a X m).2,?_⟩
  have s : F \ X ⊆ (L.erase X).biUnion id := by
    intro e he
    obtain ⟨u,k⟩ := mem_sdiff.mp he
    obtain ⟨Y,y,z⟩ := mem_biUnion.mp (l.symm ▸ u : e ∈ L.biUnion id)
    exact mem_biUnion.mpr ⟨Y,mem_erase.mpr ⟨by rintro rfl; exact k z,y⟩,z⟩
  have t := (h.mono _ _ s).trans (h.sum_bound _ id)
  have j := add_sum_erase L r m
  have p := h.pos _ (a X m).1
  simp only [id_eq] at t
  omega

end Rigidity.E3.Ordering
