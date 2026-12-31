module

public import Rigidity.Euclidean3.Covers.FlatMotion

@[expose] public section

/-! Localized version of the split-vertex ordering argument. At most three
boundary vertices and one distinguished interior vertex are charged in
addition to the duplicate labels. This suffices for the minimum-degree
estimate on a smallest region with small boundary. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Flat
open Ordering
variable {n : ℕ} {G : Graph n} {V A : Finset (Fin n)}
  {α : Type} [DecidableEq α] {R : α → α → Prop} {U : Finset α} {f : α → Fin n}

def Interior (G : Graph n) (V A : Finset (Fin n)) :=
  A ⊆ V ∧ A.Nonempty ∧ (V \ A).card ≤ 3 ∧
    ∀ W, W ⊂ A → W.Nonempty → 4 ≤ (Boundary G.Adj V W).card

lemma local_order (pr : Projection R U f G V) (reg : Interior G V A) :
    ∃ T ⊆ U, Order R T ∅ U ∅ ∧ V.card + T.card ≤ U.card + 4 := by
  obtain ⟨sub,⟨a,ha⟩,size,small⟩ := reg
  let B := insert a (V \ A)
  let D := U.filter fun x => x ∈ copies U f ∨ f x ∈ B
  have inc (x) (ux : x ∈ U) : f x ∈ V := pr.im ▸ mem_image_of_mem f ux
  have charge : Charge R U D := by
    rintro C cs ⟨b,hb⟩ _ _
    let H := Boundary R U C
    let S := (C ∩ D).image f ∪ H.image f
    let W := C.image f \ S
    by_contra! bad
    have sm : S.card < 4 :=
      lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) bad
    have enter (x y) (cx : x ∈ C) (uy : y ∈ U) (r : R x y) (out : f y ∉ S) : y ∈ C := by
      by_contra no
      have m : y ∈ H := mem_filter.mpr ⟨mem_sdiff.mpr ⟨uy,no⟩,x,cx,pr.sym r⟩
      exact out (mem_union_right _ (mem_image_of_mem f m))
    have ordinary (x) (cx : x ∈ C) (out : f x ∉ S) : x ∉ D := fun m =>
      out (mem_union_left _ (mem_image_of_mem f (mem_inter.mpr ⟨cx,m⟩)))
    have ws : W ⊂ A := by
      constructor
      · intro i h
        obtain ⟨mem,out⟩ := mem_sdiff.mp h
        obtain ⟨x,cx,rfl⟩ := mem_image.mp mem
        exact by_contra fun k => ordinary x cx out (mem_filter.mpr
          ⟨cs cx,.inr (mem_insert_of_mem (mem_sdiff.mpr ⟨inc x (cs cx),k⟩))⟩)
      intro aw
      obtain ⟨mem,out⟩ := mem_sdiff.mp (aw ha)
      obtain ⟨x,cx,eq⟩ := mem_image.mp mem
      exact ordinary x cx (by rwa [eq]) (mem_filter.mpr ⟨cs cx,.inr (by rw [eq]; exact mem_insert_self _ _)⟩)
    have wn : W.Nonempty := by
      obtain ⟨i,m,no⟩ := not_subset.mp (show ¬ (U.filter (R b)).image f ⊆ S from
        fun s => not_le_of_gt sm ((pr.degree b (cs hb)).trans (card_le_card s)))
      obtain ⟨y,hy,rfl⟩ := mem_image.mp m
      obtain ⟨u,r⟩ := mem_filter.mp hy
      exact ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem f (enter b y hb u r no),no⟩⟩
    refine not_le_of_gt sm ((small W ws wn).trans (card_le_card ?_))
    intro i hi
    obtain ⟨m,j,jw,adj⟩ := mem_filter.mp hi
    obtain ⟨iv,out⟩ := mem_sdiff.mp m
    obtain ⟨x,xu,y,yu,rfl,rfl,xy⟩ := pr.lift i iv j (sub (ws.1 jw)) adj
    obtain ⟨mem,no⟩ := mem_sdiff.mp jw
    obtain ⟨z,cz,eq⟩ := mem_image.mp mem
    have zy : z = y := by
      by_contra ne
      have c : z ∈ copies U f := mem_filter.mpr ⟨cs cz,one_lt_card.mpr
        ⟨z,mem_filter.mpr ⟨cs cz,rfl⟩,y,mem_filter.mpr ⟨yu,eq.symm⟩,ne⟩⟩
      exact ordinary z cz (by rwa [eq]) (mem_filter.mpr ⟨cs cz,.inl c⟩)
    subst z
    exact by_contra fun k => out (mem_sdiff.mpr
      ⟨mem_image_of_mem f (enter y x cz xu (pr.sym xy) k),k⟩)
  obtain ⟨T,s,o,le⟩ := economical pr.sym charge
  have diff : (D \ copies U f).card ≤ B.card := by
    have inj : Set.InjOn f (D \ copies U f : Finset α) := by
      intro x hx y hy eq
      obtain ⟨dx,no⟩ := mem_sdiff.mp hx
      obtain ⟨ux,_⟩ := mem_filter.mp dx
      have uy := (mem_filter.mp (mem_sdiff.mp hy).1).1
      by_contra ne
      exact no (mem_filter.mpr ⟨ux,one_lt_card.mpr
        ⟨x,mem_filter.mpr ⟨ux,rfl⟩,y,mem_filter.mpr ⟨uy,eq.symm⟩,ne⟩⟩)
    rw [← card_image_of_injOn inj]
    apply card_le_card
    rintro _ h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    obtain ⟨dx,no⟩ := mem_sdiff.mp m
    exact (mem_filter.mp dx).2.resolve_left no
  have b := copies_bound pr.im
  have u := card_sdiff_add_card_inter D (copies U f)
  have k : (D ∩ copies U f).card ≤ (copies U f).card := card_le_card inter_subset_right
  have l : B.card ≤ (V \ A).card + 1 := card_insert_le _ _
  exact ⟨T,s,o,by omega⟩

end Rigidity.E3.Flat
