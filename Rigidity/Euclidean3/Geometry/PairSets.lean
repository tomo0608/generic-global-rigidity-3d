module

public import Rigidity.Euclidean3.Elimination.StarStress

@[expose] public section

/-! Ordered representatives of unordered edges and elementary counts. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V A B : Finset (Fin n)} {i j v : Fin n}

def pairOf (i j : Fin n) := (min i j,max i j)

lemma pair_symm (i j : Fin n) : pairOf i j = pairOf j i := by
  rw [pairOf,pairOf,min_comm,max_comm]

lemma pair_mem (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) : pairOf i j ∈ pairs V := by
  rcases lt_or_gt_of_ne ne with k|k
  · simp [pairOf,pairs,hi,hj,min_eq_left k.le,max_eq_right k.le,k]
  simp [pairOf,pairs,hi,hj,min_eq_right k.le,max_eq_left k.le,k]

lemma pair_edge (hi : i ∈ V) (hj : j ∈ V) (e : G.Adj i j) : pairOf i j ∈ edges G V := by
  apply mem_filter.mpr
  refine ⟨pair_mem hi hj e.ne,?_⟩
  rcases lt_or_gt_of_ne e.ne with k|k
  · simpa [pairOf,min_eq_left k.le,max_eq_right k.le] using e
  simpa [pairOf,min_eq_right k.le,max_eq_left k.le] using e.symm

lemma pair_cross (d : Disjoint A B) (hi : i ∈ A) (hj : j ∈ B) : pairOf i j ∈ cross A B := by
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp d hi hj
  refine mem_filter.mpr ⟨pair_mem (mem_union_left _ hi) (mem_union_right _ hj) ne,?_⟩
  rcases lt_or_gt_of_ne ne with k|k
  · exact .inl (by simp [pairOf,min_eq_left k.le,max_eq_right k.le,hi,hj])
  exact .inr (by simp [pairOf,min_eq_right k.le,max_eq_left k.le,hi,hj])

lemma cross_card (d : Disjoint A B) : (cross A B).card = A.card * B.card := by
  have e : pairs (A ∪ B) = (pairs A ∪ pairs B) ∪ cross A B := by
    ext ⟨i,j⟩
    simp only [cross,pairs,mem_filter,mem_product,mem_union]
    tauto
  have d1 : Disjoint (pairs A) (pairs B) := disjoint_left.mpr fun _ a b =>
    disjoint_left.mp d (mem_product.mp (mem_filter.mp a).1).1 (mem_product.mp (mem_filter.mp b).1).1
  have d2 : Disjoint (pairs A ∪ pairs B) (cross A B) := by
    apply disjoint_left.mpr
    intro x h m
    rcases mem_union.mp h with k|k
    · obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp k).1
      exact (mem_filter.mp m).2.elim (fun u => disjoint_left.mp d b u.2)
        (fun u => disjoint_left.mp d a u.1)
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp k).1
    exact (mem_filter.mp m).2.elim (fun u => disjoint_left.mp d u.1 a)
      (fun u => disjoint_left.mp d u.2 b)
  have a := pairs_twice A
  have b := pairs_twice B
  have c := pairs_twice (A ∪ B)
  rw [e,card_union_of_disjoint d2,card_union_of_disjoint d1,card_union_of_disjoint d,
    add_mul,mul_add,mul_add,mul_comm B.card A.card] at c
  have l := Nat.le_mul_self A.card
  have r := Nat.le_mul_self B.card
  omega

lemma edges_insert (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    edges (addPair G i j) V = insert (pairOf i j) (edges G V) := by
  ext ⟨x,y⟩
  constructor
  · intro m
    obtain ⟨k,h|h⟩ := mem_filter.mp m
    · exact mem_insert_of_mem (mem_filter.mpr ⟨k,h⟩)
    have lt : x < y := (mem_filter.mp k).2
    apply mem_insert.mpr
    left
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_,⟨a,b⟩|⟨a,b⟩⟩
    · change x = i at a
      change y = j at b
      subst i j
      simp [pairOf,min_eq_left lt.le,max_eq_right lt.le]
    change y = i at a
    change x = j at b
    subst i j
    simp [pairOf,min_eq_right lt.le,max_eq_left lt.le]
  intro m
  rcases mem_insert.mp m with eq|k
  · rw [eq]
    exact pair_edge hi hj (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl ⟨rfl,rfl⟩⟩))
  exact mem_filter.mpr ⟨(mem_filter.mp k).1,.inl (mem_filter.mp k).2⟩

lemma pair_closed (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    pairOf i j ∈ RankClosure V (euclideanRank V) (edges G V) ↔ Closed G V i j := by
  rw [RankClosure,mem_filter,← edges_insert hi hj ne,euclideanRank_edges,euclideanRank_edges]
  exact ⟨fun h => ⟨ne,hi,hj,h.2⟩,fun e => ⟨pair_mem hi hj ne,e.2.2.2⟩⟩

lemma star_card (hv : v ∈ V) : (starAt (edges G V) v).card = (nbr G V v).card := by
  have eq : starAt (edges G V) v = (nbr G V v).image (pairOf v) := by
    ext ⟨i,j⟩
    constructor
    · intro m
      obtain ⟨e,h⟩ := mem_filter.mp m
      obtain ⟨k,a⟩ := mem_filter.mp e
      obtain ⟨s,lt⟩ := mem_filter.mp k
      obtain ⟨iv,jv⟩ := mem_product.mp s
      change i < j at lt
      change i = v ∨ j = v at h
      rcases h with rfl|rfl
      · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨jv,a⟩,by simp [pairOf,min_eq_left lt.le,max_eq_right lt.le]⟩
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨iv,a.symm⟩,by simp [pairOf,min_eq_right lt.le,max_eq_left lt.le]⟩
    intro m
    obtain ⟨x,hx,eq⟩ := mem_image.mp m
    rw [← eq]
    obtain ⟨k,a⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨pair_edge hv k a,?_⟩
    rcases le_total v x with l|l
    · exact .inl (min_eq_left l)
    exact .inr (max_eq_left l)
  rw [eq,card_image_of_injective]
  intro a b h
  have e := congrArg (fun e : Fin n × Fin n => e.1.val + e.2.val) h
  rcases le_total v a with l|l <;> rcases le_total v b with k|k <;>
    simp [pairOf,min_eq_left,min_eq_right,max_eq_left,max_eq_right,l,k] at e <;> omega

lemma Shell.weaken {L : Blocks n} (h : Shell V 2 L) : Shell V 3 L :=
  ⟨h.size,h.overlap.imp fun k => Nat.le_trans k (by decide),h.order⟩

end Rigidity.E3
