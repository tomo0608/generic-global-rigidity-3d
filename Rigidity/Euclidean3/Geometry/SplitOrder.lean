module

public import Rigidity.Euclidean3.Elimination.Terminals

@[expose] public section

/-! Splitting vertices in a 4-connected graph. Duplicate copies pay for
the extra extrema needed by an order of the split graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Ordering
variable {α : Type} [DecidableEq α] {R : α → α → Prop} {U C : Finset α}
  {n : ℕ} {f : α → Fin n} {G : Graph n} {V : Finset (Fin n)}

def copies (U : Finset α) (f : α → Fin n) :=
  U.filter fun i => 1 < (U.filter fun j => f j = f i).card

omit [DecidableEq α] in
lemma copies_bound (im : U.image f = V) :
    (copies U f).card + 2 * V.card ≤ 2 * U.card := by
  have m : Set.MapsTo f U V := fun x hx => im ▸ mem_image_of_mem f hx
  have k : Set.MapsTo f (copies U f) V := fun x hx => m (mem_filter.mp hx).1
  rw [card_eq_sum_card_fiberwise k,card_eq_sum_card_fiberwise m,
    show 2 * V.card = ∑ _i ∈ V, (2:ℕ) by simp [mul_comm],mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (im.symm ▸ hi : i ∈ U.image f)
  have pos := card_pos.mpr (show (U.filter fun j => f j = f x).Nonempty from
    ⟨_,mem_filter.mpr ⟨hx,rfl⟩⟩)
  by_cases b : 1 < (U.filter fun j => f j = f x).card
  · have le := card_le_card (filter_subset_filter (fun j => f j = f x)
      (show copies U f ⊆ U from filter_subset _ _))
    omega
  have z : (copies U f).filter (fun j => f j = f x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j e
    obtain ⟨a,bj⟩ := mem_filter.mp e
    exact b (bj ▸ (mem_filter.mp a).2)
  rw [z,card_empty]
  omega

lemma cut_of_via {S : Finset (Fin n)} {i j : Fin n} (path : Via G (V \ S) i j)
    (P : Fin n → Prop) (step : ∀ a ∈ V \ S, ∀ b ∈ V \ S, G.Adj a b → P a → P b)
    (hi : i ∈ V \ S) (hj : j ∈ V \ S) : P i → P j := by
  induction path with
  | refl => exact id
  | edge h => exact step _ hi _ hj h
  | join m _ _ a b => exact fun e => b m hj (a hi m e)

structure Projection (R : α → α → Prop) (U : Finset α) (f : α → Fin n)
    (G : Graph n) (V : Finset (Fin n)) : Prop where
  sym : Symmetric R
  im : U.image f = V
  lift : ∀ i ∈ V, ∀ j ∈ V, G.Adj i j → ∃ x ∈ U, ∃ y ∈ U, f x = i ∧ f y = j ∧ R x y
  degree : ∀ x ∈ U, 4 ≤ ((U.filter (R x)).image f).card

lemma Projection.charge (pr : Projection R U f G V) (hc : Conn G V 4) :
    Charge R U (copies U f) := by
  rintro C cs ⟨a,ac⟩ _ ⟨b,bm⟩
  let H := Boundary R U C
  let S := (C ∩ copies U f).image f ∪ H.image f
  by_contra! bad
  have small : S.card < 4 :=
    lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) bad
  have maps (x) (hx : x ∈ U) : f x ∈ V := pr.im ▸ mem_image_of_mem f hx
  have sub : S ⊆ V := by
    apply union_subset
    · rintro i m
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact maps _ (cs (mem_inter.mp hx).1)
    intro i m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact maps _ (mem_sdiff.mp (mem_filter.mp hx).1).1
  have pick (x) (hx : x ∈ U) : ∃ y ∈ U, R x y ∧ f y ∈ V \ S := by
    obtain ⟨i,m,no⟩ := not_subset.mp (show ¬ (U.filter (R x)).image f ⊆ S from
      fun s => not_le_of_gt small ((pr.degree _ hx).trans (card_le_card s)))
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨u,r⟩ := mem_filter.mp hy
    exact ⟨y,u,r,mem_sdiff.mpr ⟨maps _ u,no⟩⟩
  have unique (x) (ux : x ∈ U) (fx : f x ∈ V \ S) (k : f x ∈ C.image f) : x ∈ C := by
    obtain ⟨y,hy,e⟩ := mem_image.mp k
    by_cases eq : x = y
    · exact eq.symm ▸ hy
    have d : y ∈ copies U f := mem_filter.mpr ⟨cs hy,one_lt_card.mpr
      ⟨x,mem_filter.mpr ⟨ux,e.symm⟩,y,mem_filter.mpr ⟨cs hy,rfl⟩,eq⟩⟩
    exact ((mem_sdiff.mp fx).2 (mem_union_left _ (mem_image.mpr
      ⟨y,mem_inter.mpr ⟨hy,d⟩,e⟩))).elim
  have enter (x y) (cx : x ∈ C) (uy : y ∈ U) (fy : f y ∈ V \ S) (r : R x y) : y ∈ C := by
    by_contra no
    have m : y ∈ H := mem_filter.mpr ⟨mem_sdiff.mpr ⟨uy,no⟩,x,cx,pr.sym r⟩
    exact (mem_sdiff.mp fy).2 (mem_union_right _ (mem_image_of_mem f m))
  obtain ⟨i,iu,ai,fi⟩ := pick a (cs ac)
  obtain ⟨bu,out⟩ := mem_sdiff.mp bm
  obtain ⟨j,ju,bj,fj⟩ := pick b bu
  have atj : f j ∈ C.image f := by
    refine cut_of_via (hc.2 _ sub small _ fi _ fj) (fun v => v ∈ C.image f)
      ?_ fi fj (mem_image_of_mem f (enter a i ac iu fi ai))
    intro v hv w hw adj m
    obtain ⟨x,hx,y,hy,rfl,rfl,r⟩ := pr.lift _ (mem_sdiff.mp hv).1 _ (mem_sdiff.mp hw).1 adj
    exact mem_image_of_mem f (enter x y (unique x hx hv m) hy hw r)
  exact out (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨bu,fun k => out (mem_union_left _ k)⟩,j,unique j ju fj atj,bj⟩))

theorem Projection.order (pr : Projection R U f G V) (hc : Conn G V 4) :
    ∃ T ⊆ U, Order R T ∅ U ∅ ∧ V.card + T.card ≤ U.card + 2 := by
  obtain ⟨T,s,o,h⟩ := economical pr.sym (pr.charge hc)
  have b := copies_bound pr.im
  exact ⟨T,s,o,by omega⟩

end Rigidity.E3.Ordering
