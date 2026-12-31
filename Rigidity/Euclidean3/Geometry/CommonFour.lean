module

public import Rigidity.Euclidean3.Elimination.FiveBranch
public import Rigidity.Euclidean3.Geometry.Scale

@[expose] public section

/-! Theorem 4. The converse follows from interpolation at the four
common neighbours. The extra conclusions use the exclusion of type A. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {S D : Finset (Fin n)} {p r : Config n 4}

theorem fixed_iff_closed (hp : AlgebraicGeneric p) {i j} (ne : i ≠ j) :
    FixedPair {q | Motion G p q} p i j ↔ Closed G univ i j := by
  obtain ⟨x,a,hx,nz,rfl⟩ := normalized_generic hp
  exact (hom_closed hx nz ne).symm

lemma fixed_trivial (hp : AlgebraicGeneric p) (sz : 4 ≤ S.card) (aff : AffineOn S p r)
    (fixed : ∀ i ∈ S, ∀ j ∈ S, sigma p r i j = 0) : TrivialOn S p r := by
  obtain ⟨M,fit⟩ := aff
  refine ⟨M,?_,fit⟩
  have h (i) (m : i ∈ S) : (Mᵀ + M) *ᵥ p i = 0 := by
    have k := opposite hp sz fit (fixed i m)
    rw [fit i m] at k
    rw [add_mulVec,k,add_neg_cancel]
  have zero : Mᵀ + M = 0 := by
    ext i j
    have t : (Mᵀ + M) i = 0 := orthogonal_four hp sz _ (fun x m => by
      rw [dotProduct_comm]; exact congrFun (h x m) i)
    exact congrFun t j
  exact eq_neg_of_add_eq_zero_left zero

lemma common_affine (hp : AlgebraicGeneric p) (d : CommonFour G univ S D)
    (m : Motion G p r) : AffineOn S p r := by
  obtain ⟨L,h⟩ := interpolation hp d.2.1
  refine ⟨-(L r)ᵀ,fun i hi => ?_⟩
  rw [neg_mulVec]
  apply opposite hp d.2.1.ge (h r)
  intro j hj
  have e := d.2.2 j hj i hi
  have z := (fixed_iff_closed hp e.1).mpr e r m
  simpa [sigma,add_comm] using z

lemma common_nontrivial (hp : AlgebraicGeneric p) (d : CommonFour G univ S D)
    (ne : (missing G univ S).Nonempty) :
    AffineNontrivial {q | Motion G p q} S p := by
  refine ⟨fun _ => common_affine hp d,?_⟩
  obtain ⟨e,m⟩ := ne
  obtain ⟨k,no⟩ := mem_filter.mp m
  obtain ⟨ij,lt⟩ := mem_filter.mp k
  obtain ⟨i,j⟩ := mem_product.mp ij
  by_contra! all
  apply no
  apply (fixed_iff_closed hp lt.ne).mp
  intro q h
  obtain ⟨K,sk,f⟩ := all q h
  rw [sigma,f _ i,f _ j]
  exact skew_pair sk _ _

def FiveForward : Prop :=
  ∀ {n} (G : Graph n) (p : Config n 4), AlgebraicGeneric p →
    ∀ S : Finset (Fin n), S.card = 5 → AffineNontrivial {r | Motion G p r} S p →
      ∃ D, CommonFour G univ S D

lemma affine_missing (jt : Source.jt44) (hp : AlgebraicGeneric p) (sz : S.card = 5)
    (a : AffineNontrivial {q | Motion G p q} S p) : missing G univ S = pairs S := by
  apply filter_true_of_mem
  intro e he
  obtain ⟨ij,lt⟩ := mem_filter.mp he
  obtain ⟨i,j⟩ := mem_product.mp ij
  exact fun k => (jt G p hp S sz).1
    ⟨a,_,i,_,j,lt.ne,(fixed_iff_closed hp lt.ne).mpr k⟩

theorem affine_five (jt : Source.jt44) (forward : FiveForward) : Statement.affineFive := by
  intro n G p hp S sz
  refine ⟨⟨fun h => ⟨forward G p hp S sz h,?_⟩,?_⟩,
    fun h => ⟨affine_one_dim jt hp sz h,affine_missing jt hp sz h⟩⟩
  · rw [affine_missing jt hp sz h]
    have k := pairs_twice S
    exact card_pos.mp (by rw [sz] at k; omega)
  rintro ⟨⟨D,d⟩,e⟩
  exact common_nontrivial hp d e

theorem common_unique (sz : S.card = 5) (nonempty : (missing G univ S).Nonempty)
    (d : CommonFour G univ S D) {E} (e : CommonFour G univ S E) : D = E := by
  obtain ⟨p,hp⟩ := generic_exists n
  obtain ⟨a,hy,nz⟩ := generic_scale hp
  obtain ⟨_,r,m,nottriv⟩ := common_nontrivial hy d nonempty
  obtain ⟨A,fit⟩ := common_affine hy d m
  by_contra ne
  have ds : Disjoint S (D ∪ E) := by
    apply disjoint_left.mpr
    intro i h k
    rcases mem_union.mp k with t|t
    · exact (mem_sdiff.mp (d.1 t)).2 h
    exact (mem_sdiff.mp (e.1 t)).2 h
  have lt : D ⊂ D ∪ E := by
    refine ⟨subset_union_left,fun s => ne ?_⟩
    exact (eq_of_subset_of_card_le (Subset.trans subset_union_right s) (by rw [d.2.1,e.2.1])).symm
  have big : 10 ≤ (S ∪ (D ∪ E)).card := by
    have t := card_lt_card lt
    rw [card_union_of_disjoint ds,sz]
    rw [d.2.1] at t
    omega
  refine nottriv ⟨A,ten_skew hp nz big ?_,fit⟩
  intro i h
  have k := (show Motion G (homogenize p a) r from m).1 i
  rcases mem_union.mp h with x|x
  · rw [fit i x] at k
    exact k
  have z (j) (hj : j ∈ S) : Closed G univ i j :=
    (mem_union.mp x).elim (fun l => d.2.2 _ l j hj) (fun l => e.2.2 _ l j hj)
  have op := opposite (i := i) hy (show 4 ≤ S.card by omega) fit
    (fun j hj => (fixed_iff_closed hy (z j hj).1).mpr (z j hj) _ m)
  rw [op,dotProduct_neg,neg_eq_zero,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec] at k
  exact k

end Rigidity.E3
