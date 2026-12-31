module

public import Rigidity.Euclidean3.Geometry.Basic

@[expose] public section

/-! Ordering a finite graph with prescribed possible extrema. A set of
terminals suffices iff it meets every nonempty region with at most one
outside neighbour. Only the sufficiency direction is needed here. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Ordering
variable {α : Type} [DecidableEq α] {R : α → α → Prop}
  {T A B C D S U W : Finset α} {x : α}

def Hits (R : α → α → Prop) (x : α) (A : Finset α) := ∃ y ∈ A, R x y
omit [DecidableEq α] in
lemma Hits.mono (h : Hits R x A) (s : A ⊆ B) : Hits R x B :=
  let ⟨y,m,e⟩ := h; ⟨y,s m,e⟩

inductive Order (R : α → α → Prop) (T : Finset α) : Finset α → Finset α → Finset α → Prop
  | nil (A B : Finset α) : Order R T A ∅ B
  | cons {x : α} {A S B : Finset α} : x ∉ S → (x ∈ T ∨ Hits R x A ∧ Hits R x (S ∪ B)) →
      Order R T (insert x A) S B → Order R T A (insert x S) B

lemma Order.mono (o : Order R T A S B) {L H} (l : A ⊆ L) (h : B ⊆ H) : Order R T L S H := by
  induction o generalizing L with
  | nil => exact .nil _ _
  | @cons x A S B e a _ ih =>
    exact .cons e (a.imp_right fun k =>
      ⟨k.1.mono l,k.2.mono (union_subset_union (Subset.refl _) h)⟩)
      (ih (insert_subset_insert _ l) h)

lemma Order.join (o : Order R T A S (W ∪ B)) (d : Disjoint S W)
    (q : Order R T (S ∪ A) W B) : Order R T A (S ∪ W) B := by
  generalize hb : W ∪ B = H at o
  induction o with
  | nil => simpa using q
  | @cons x A S H e a _ ih =>
    subst H
    obtain ⟨out,ds⟩ := disjoint_insert_left.mp d
    rw [insert_union]
    refine .cons (by simp [e,out]) (by rwa [union_assoc]) (ih ds ?_ rfl)
    rwa [union_insert,← insert_union]

def Exit (R : α → α → Prop) (C B : Finset α) (x : α) :=
  ∀ D ⊆ C, x ∈ D → ∃ z ∈ D, Hits R z ((C \ D) ∪ B)

lemma step (hx : x ∈ C) (h : Exit R C B x) (no : ¬ Hits R x B) :
    ∃ y ∈ C.erase x, R x y ∧ Exit R (C.erase x) B y := by
  let D := C.filter fun i => i = x ∨ ¬ Exit R (C.erase x) B i
  obtain ⟨z,m,w,u,e⟩ := h D (filter_subset _ _) (mem_filter.mpr ⟨hx,.inl rfl⟩)
  rcases (mem_filter.mp m).2 with rfl | bad
  · have k := mem_sdiff.mp ((mem_union.mp u).resolve_right fun b => no ⟨_,b,e⟩)
    have q : ¬ (w = z ∨ ¬ Exit R (C.erase z) B w) :=
      fun t => k.2 (mem_filter.mpr ⟨k.1,t⟩)
    exact ⟨w,mem_erase.mpr ⟨fun a => q (.inl a),k.1⟩,e,by_contra fun a => q (.inr a)⟩
  unfold Exit at bad
  push_neg at bad
  obtain ⟨L,ls,lz,j⟩ := bad
  apply (j z lz ⟨w,?_,e⟩).elim
  rcases mem_union.mp u with k|k
  · obtain ⟨wc,out⟩ := mem_sdiff.mp k
    have wx : w ≠ x := fun a => out (mem_filter.mpr ⟨wc,.inl a⟩)
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨wx,wc⟩,fun wl => ?_⟩)
    exact out (mem_filter.mpr ⟨wc,.inr fun ex => by
      obtain ⟨i,hi,hit⟩ := ex L ls wl
      exact j i hi hit⟩)
  exact mem_union_right _ k

lemma ear (sym : Symmetric R) (hx : x ∈ C) (left : Hits R x A) (h : Exit R C B x) :
    ∃ W ⊆ C, x ∈ W ∧ Order R T A W B := by
  induction C using Finset.strongInductionOn generalizing x A with
  | _ C ih =>
    by_cases b : Hits R x B
    · exact ⟨{x},singleton_subset_iff.mpr hx,mem_singleton_self _,
        .cons (by simp) (.inr ⟨left,b.mono subset_union_right⟩) (.nil _ _)⟩
    obtain ⟨y,hy,e,q⟩ := step hx h b
    obtain ⟨W,s,ne,o⟩ := ih _ (erase_ssubset hx) hy
      (show Hits R y (insert x A) from ⟨x,mem_insert_self _ _,sym e⟩) q
    exact ⟨insert x W,insert_subset hx (Subset.trans s (erase_subset _ _)),mem_insert_self _ _,
      .cons (fun a => (mem_erase.mp (s a)).1 rfl) (.inr ⟨left,⟨y,mem_union_left _ ne,e⟩⟩) o⟩


def Linked (R : α → α → Prop) (C : Finset α) :=
  ∀ D, D ⊂ C → D.Nonempty → ∃ z ∈ D, Hits R z (C \ D)

lemma Order.extend (o : Order R T A S B) (sym : Symmetric R) (con : Linked R C)
    (dis : Disjoint S C) (two : 2 ≤ (S.filter fun i => Hits R i C).card) :
    ∃ W ⊆ C, W.Nonempty ∧ Order R T A (S ∪ W) B := by
  induction o with
  | nil => simp at two
  | @cons x A S B no val ord ih =>
    obtain ⟨out,d⟩ := disjoint_insert_left.mp dis
    rw [filter_insert] at two
    by_cases h : Hits R x C
    · rw [if_pos h,card_insert_of_notMem (by simp [no])] at two
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.filter fun i => Hits R i C).card by omega)
      obtain ⟨ys,z,zc,yz⟩ := mem_filter.mp hy
      obtain ⟨i,ic,xi⟩ := h
      have ex : Exit R C (S ∪ B) i := by
        intro D ds di
        by_cases eq : C ⊆ D
        · exact ⟨z,eq zc,y,mem_union_right _ (mem_union_left _ ys),sym yz⟩
        obtain ⟨a,m,k⟩ := con D ⟨ds,eq⟩ ⟨i,di⟩
        exact ⟨a,m,k.mono subset_union_left⟩
      obtain ⟨W,ws,wi,q⟩ := ear (T := T) sym ic
        (show Hits R i (insert x A) from ⟨_,mem_insert_self _ _,sym xi⟩) ex
      refine ⟨W,ws,⟨_,wi⟩,?_⟩
      rw [insert_union,union_comm S]
      refine .cons (by simp [no,show x ∉ W from fun k => out (ws k)])
        (val.imp_right fun k => ⟨k.1,k.2.mono (union_subset_union subset_union_right (Subset.refl _))⟩)
        (q.join (Disjoint.mono_left ws d.symm) (ord.mono subset_union_right (Subset.refl _)))
    rw [if_neg h] at two
    obtain ⟨W,ws,ne,q⟩ := ih d two
    refine ⟨W,ws,ne,?_⟩
    rw [insert_union]
    exact .cons (by simp [no,show x ∉ W from fun k => out (ws k)])
      (val.imp_right fun k => ⟨k.1,k.2.mono (union_subset_union subset_union_left (Subset.refl _))⟩) q

lemma component (sym : Symmetric R) (ne : U.Nonempty) :
    ∃ C ⊆ U, C.Nonempty ∧ Linked R C ∧ ∀ x ∈ U, Hits R x C → x ∈ C := by
  let P := fun C => Finset.Nonempty C ∧ ∀ x ∈ U, Hits R x C → x ∈ C
  obtain ⟨C,hc,m⟩ := exists_min_image (U.powerset.filter P) Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,fun _ h _ => h⟩⟩
  obtain ⟨s,l,e⟩ := mem_filter.mp hc
  refine ⟨C,mem_powerset.mp s,l,?_,e⟩
  intro D ds nd
  by_contra! bad
  refine not_le_of_gt (card_lt_card ds) (m D (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans ds.1 (mem_powerset.mp s)),nd,?_⟩))
  rintro x hx ⟨y,hy,a⟩
  exact by_contra fun k => bad y hy ⟨x,mem_sdiff.mpr ⟨e x hx ⟨y,ds.1 hy,a⟩,k⟩,sym a⟩

def Boundary (R : α → α → Prop) (U C : Finset α) :=
  (U \ C).filter fun x => Hits R x C

def Terminals (R : α → α → Prop) (U T : Finset α) :=
  ∀ C ⊆ U \ T, C.Nonempty → 2 ≤ (Boundary R U C).card

theorem order_of_terminals (sym : Symmetric R) (sub : T ⊆ U) (h : Terminals R U T) :
    Order R T ∅ U ∅ := by
  have init (A S : Finset α) (s : S ⊆ T) : Order R T A S ∅ := by
    induction S using Finset.induction_on generalizing A with
    | empty => exact .nil _ _
    | @insert x S no ih =>
      exact .cons no (.inl (s (mem_insert_self _ _))) (ih _ (Subset.trans (subset_insert _ _) s))
  obtain ⟨S,m,g⟩ := exists_max_image (U.powerset.filter
      fun S => T ⊆ S ∧ Order R T ∅ S ∅) Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.refl _,init _ _ (Subset.refl _)⟩⟩
  obtain ⟨s,ts,o⟩ := mem_filter.mp m
  have su := mem_powerset.mp s
  by_cases eq : U ⊆ S
  · rwa [Subset.antisymm eq su]
  obtain ⟨C,cs,ne,con,cl⟩ := component sym (sdiff_nonempty.mpr eq)
  have ds : Disjoint S C := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (cs b)).2 a
  have two : 2 ≤ (S.filter fun i => Hits R i C).card := by
    refine le_trans (h C (Subset.trans cs (sdiff_subset_sdiff (Subset.refl _) ts)) ne)
      (card_le_card ?_)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨u,k⟩ := mem_sdiff.mp a
    exact mem_filter.mpr ⟨by_contra fun ns => k (cl x (mem_sdiff.mpr ⟨u,ns⟩) b),b⟩
  obtain ⟨W,ws,wn,q⟩ := o.extend sym con ds two
  have bound := g (S ∪ W) (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset su (Subset.trans ws (Subset.trans cs sdiff_subset))),
    Subset.trans ts subset_union_left,q⟩)
  rw [card_union_of_disjoint (Disjoint.mono_right ws ds)] at bound
  have pos := card_pos.mpr wn
  omega

end Rigidity.E3.Ordering
