module

public import Rigidity.Euclidean3.Geometry.Ordering

@[expose] public section

/-! Minimal sets of allowable endpoints. Two overlapping private regions
with boundary at most one must have an isolated union. Charge them together. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Ordering
variable {α : Type} [DecidableEq α] {R : α → α → Prop}
  {T A B C D S U W I : Finset α} {x : α}

lemma boundary_submod (R : α → α → Prop) (U A B : Finset α) :
    (Boundary R U (A ∩ B)).card + (Boundary R U (A ∪ B)).card ≤
      (Boundary R U A).card + (Boundary R U B).card := by
  let N := fun C => C ∪ Boundary R U C
  have inc {C D} (s : C ⊆ D) : N C ⊆ N D := by
    intro x h
    by_cases m : x ∈ D
    · exact mem_union_left _ m
    obtain ⟨k,v⟩ := mem_filter.mp ((mem_union.mp h).resolve_left fun e => m (s e))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,m⟩,v.mono s⟩)
  have u : N (A ∪ B) ⊆ N A ∪ N B := by
    intro i h
    rcases mem_union.mp h with k|k
    · exact union_subset_union (show A ⊆ N A from subset_union_left) subset_union_left k
    obtain ⟨m,j,mj,ij⟩ := mem_filter.mp k
    obtain ⟨iu,no⟩ := mem_sdiff.mp m
    rcases mem_union.mp mj with ja|jb
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨iu,fun a => no (mem_union_left _ a)⟩,j,ja,ij⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨iu,fun a => no (mem_union_right _ a)⟩,j,jb,ij⟩))
  have eq (C) : (N C).card = C.card + (Boundary R U C).card :=
    card_union_of_disjoint (disjoint_left.mpr fun _ m k => (mem_sdiff.mp (mem_filter.mp k).1).2 m)
  have i : N (A ∩ B) ⊆ N A ∩ N B := subset_inter (inc inter_subset_left) (inc inter_subset_right)
  have a := card_le_card u
  have b := card_le_card i
  have c := card_union_add_card_inter (N A) (N B)
  have d := card_union_add_card_inter A B
  rw [eq,eq] at c
  rw [eq] at a b
  omega

def Private (R : α → α → Prop) (U T : Finset α) (x : α) (C : Finset α) :=
  C ⊆ U ∧ x ∈ C ∧ (∀ y ∈ C, y ∈ T → y = x) ∧ (Boundary R U C).card ≤ 1

lemma minimal (R : α → α → Prop) (U : Finset α) :
    ∃ T ⊆ U, Terminals R U T ∧ ∀ x ∈ T, ∃ C, Private R U T x C := by
  have ok : Terminals R U U := by
    rintro C s ⟨x,h⟩
    exact ((mem_sdiff.mp (s h)).2 (mem_sdiff.mp (s h)).1).elim
  obtain ⟨T,m,k⟩ := exists_min_image (U.powerset.filter (Terminals R U)) Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ok⟩⟩
  obtain ⟨p,t⟩ := mem_filter.mp m
  have sub := mem_powerset.mp p
  refine ⟨T,sub,t,fun x hx => ?_⟩
  have no : ¬ Terminals R U (T.erase x) := fun c => not_le_of_gt (card_lt_card (erase_ssubset hx))
    (k _ (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset x T) sub),c⟩))
  unfold Terminals at no
  push_neg at no
  obtain ⟨C,s,n,b⟩ := no
  have un (y) (m : y ∈ C) (u : y ∈ T) : y = x :=
    by_contra fun ne => (mem_sdiff.mp (s m)).2 (mem_erase.mpr ⟨ne,u⟩)
  refine ⟨C,Subset.trans s sdiff_subset,?_,un,by omega⟩
  by_contra out
  exact not_le_of_gt b (t C (fun y hy => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (s hy)).1,fun u => out (un y hy u ▸ hy)⟩) n)

lemma private_join (h : Terminals R U T) {i j : α} (ne : i ≠ j)
    (a : Private R U T i A) (b : Private R U T j B) (meet : ¬ Disjoint A B) :
    Boundary R U (A ∪ B) = ∅ := by
  obtain ⟨x,ha,hb⟩ := not_disjoint_iff.mp meet
  have s : A ∩ B ⊆ U \ T := by
    intro y m
    obtain ⟨ya,yb⟩ := mem_inter.mp m
    exact mem_sdiff.mpr ⟨a.1 ya,fun k => ne ((a.2.2.1 _ ya k).symm.trans (b.2.2.1 _ yb k))⟩
  have lo := h _ s ⟨x,mem_inter.mpr ⟨ha,hb⟩⟩
  have up := boundary_submod R U A B
  have ea := a.2.2.2
  have eb := b.2.2.2
  exact card_eq_zero.mp (by omega)

lemma cut_off (sym : Symmetric R) (cl : Boundary R U D = ∅)
    (cs : C ⊆ U) : Boundary R U (C \ D) ⊆ Boundary R U C := by
  intro x m
  obtain ⟨k,y,v,e⟩ := mem_filter.mp m
  obtain ⟨yu,yn⟩ := mem_sdiff.mp v
  have nx : x ∉ D := fun xd => Finset.notMem_empty y (cl ▸
    (show y ∈ Boundary R U D from mem_filter.mpr ⟨mem_sdiff.mpr ⟨cs yu,yn⟩,x,xd,sym e⟩))
  obtain ⟨xu,out⟩ := mem_sdiff.mp k
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨xu,fun xc => out (mem_sdiff.mpr ⟨xc,nx⟩)⟩,y,yu,e⟩


def Charge (R : α → α → Prop) (U D : Finset α) :=
  ∀ C ⊆ U, C.Nonempty → (Boundary R U C).card ≤ 1 →
    (U \ (C ∪ Boundary R U C)).Nonempty →
    4 ≤ (C ∩ D).card + (Boundary R U C).card

lemma outside (ts : T ⊆ U) (big : 3 ≤ T.card)
    (k : (T ∩ C).card + (Boundary R U C).card ≤ 2) :
    (U \ (C ∪ Boundary R U C)).Nonempty := by
  apply sdiff_nonempty.mpr
  intro s
  have sub : T ⊆ T ∩ C ∪ Boundary R U C := by
    intro x h
    rcases mem_union.mp (s (ts h)) with m|m
    · exact mem_union_left _ (mem_inter.mpr ⟨h,m⟩)
    exact mem_union_right _ m
  have u := (card_le_card sub).trans (card_union_le _ _)
  omega

lemma pay (sym : Symmetric R) (h : Terminals R U T) (ts : T ⊆ U) (big : 3 ≤ T.card)
    (charge : Charge R U D) (is : I ⊆ T)
    (pr : ∀ i ∈ I, ∃ A ⊆ W, Private R U T i A) :
    2 * I.card ≤ (W ∩ D).card := by
  induction I using Finset.strongInductionOn generalizing W with
  | _ I ih =>
    by_cases empty : I = ∅
    · simp [empty]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨A,aw,a⟩ := pr i hi
    have take (K C : Finset α) (ks : K ⊆ I) (ik : i ∈ K) (cw : C ⊆ W)
        (price : 2 * K.card ≤ (C ∩ D).card)
        (rest : ∀ j ∈ I \ K, ∃ B ⊆ W \ C, Private R U T j B) :
        2 * I.card ≤ (W ∩ D).card := by
      have strict : I \ K ⊂ I := ⟨sdiff_subset,fun z => (mem_sdiff.mp (z hi)).2 ik⟩
      have u := ih _ strict (Subset.trans sdiff_subset is) rest
      have d : Disjoint ((W \ C) ∩ D) (C ∩ D) := disjoint_left.mpr fun _ m n =>
        (mem_sdiff.mp (mem_inter.mp m).1).2 (mem_inter.mp n).1
      have sub : ((W \ C) ∩ D) ∪ (C ∩ D) ⊆ W ∩ D :=
        union_subset (inter_subset_inter sdiff_subset (Subset.refl _))
          (inter_subset_inter cw (Subset.refl _))
      have k := card_le_card sub
      rw [card_union_of_disjoint d] at k
      have c := card_sdiff_add_card_eq_card ks
      omega
    by_cases bad : ∃ j ∈ I, j ≠ i ∧ ∃ B ⊆ W, Private R U T j B ∧ ¬ Disjoint A B
    · obtain ⟨j,hj,ne,B,bw,b,meet⟩ := bad
      have cl := private_join h ne.symm a b meet
      have sz : ({i,j} : Finset α).card = 2 := by simp [ne.symm]
      have sub : T ∩ (A ∪ B) ⊆ {i,j} := by
        intro x hx
        obtain ⟨t,m⟩ := mem_inter.mp hx
        rcases mem_union.mp m with e|e
        · exact mem_insert.mpr (.inl (a.2.2.1 x e t))
        exact mem_insert.mpr (.inr (mem_singleton.mpr (b.2.2.1 x e t)))
      have q := outside (R := R) (C := A ∪ B) ts big (by
        rw [cl,card_empty,add_zero,← sz]; exact card_le_card sub)
      have cost := charge _ (union_subset a.1 b.1) ⟨i,mem_union_left _ a.2.1⟩ (by simp [cl]) q
      rw [cl,card_empty] at cost
      refine take {i,j} (A ∪ B) (insert_subset hi (singleton_subset_iff.mpr hj))
        (mem_insert_self _ _) (union_subset aw bw) (by omega) ?_
      intro x hx
      obtain ⟨xi,out⟩ := mem_sdiff.mp hx
      obtain ⟨C,cw,c⟩ := pr x xi
      have no : x ∉ A ∪ B := fun m => out (sub (mem_inter.mpr ⟨is xi,m⟩))
      exact ⟨C \ (A ∪ B),sdiff_subset_sdiff cw (Subset.refl _),
        Subset.trans sdiff_subset c.1,mem_sdiff.mpr ⟨c.2.1,no⟩,
        fun y e => c.2.2.1 y (mem_sdiff.mp e).1,
        (card_le_card (cut_off sym cl c.1)).trans c.2.2.2⟩
    have sub : T ∩ A ⊆ {i} := fun x m =>
      mem_singleton.mpr (a.2.2.1 x (mem_inter.mp m).2 (mem_inter.mp m).1)
    have lo := a.2.2.2
    have u := card_le_card sub
    rw [card_singleton] at u
    have cost := charge _ a.1 ⟨i,a.2.1⟩ lo (outside ts big (by omega))
    refine take {i} A (singleton_subset_iff.mpr hi) (mem_singleton_self _) aw
      (by rw [card_singleton]; omega) ?_
    intro j e
    obtain ⟨ji,out⟩ := mem_sdiff.mp e
    obtain ⟨B,bw,b⟩ := pr j ji
    have dis : Disjoint A B := by_contra fun z =>
      bad ⟨j,ji,fun e => out (mem_singleton.mpr e),B,bw,b,z⟩
    exact ⟨B,fun x hx => mem_sdiff.mpr ⟨bw hx,fun m => disjoint_left.mp dis m hx⟩,b⟩

theorem economical (sym : Symmetric R) (charge : Charge R U D) :
    ∃ T ⊆ U, Order R T ∅ U ∅ ∧ 2 * T.card ≤ D.card + 4 := by
  obtain ⟨T,s,h,g⟩ := minimal R U
  refine ⟨T,s,order_of_terminals sym s h,?_⟩
  by_cases big : 3 ≤ T.card
  · have k := pay (W := U) sym h s big charge (Subset.refl _) (fun i m => by
      obtain ⟨C,c⟩ := g i m
      exact ⟨C,c.1,c⟩)
    have q : (U ∩ D).card ≤ D.card := card_le_card inter_subset_right
    omega
  omega

end Rigidity.E3.Ordering
