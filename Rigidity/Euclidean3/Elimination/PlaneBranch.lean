module

public import Rigidity.Euclidean3.Geometry.Hollow

@[expose] public section

/-! The non-affine branch of §5, including the exact cut of changed
distances and both size restrictions in the partition. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
namespace Star
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q : Config n 3} {v : Fin n}

def side (p q : Config n 3) (W : Finset (Fin n)) (a : W) :=
  W.filter fun i => sq (q i) (q a) ≠ sq (p i) (p a)

lemma mem_side (a : W) (i : W) : i.val ∈ side p q W a ↔ delta p q W a i ≠ 0 :=
  ⟨fun m e => (mem_filter.mp m).2 (sub_eq_zero.mp e),
    fun h => mem_filter.mpr ⟨i.property,fun e => h (sub_eq_zero.mpr e)⟩⟩

lemma side_big (s : Step G V v) (w : Witness G V v p q)
    (a b : nbr G V v) (ab : delta p q (nbr G V v) a b ≠ 0) :
    2 ≤ (side p q (nbr G V v) a).card := by
  obtain ⟨j,nz,m⟩ := redundant_support s w.1 (delta_mem w s.1 a) b ab
  exact one_lt_card.mpr ⟨j.val,(mem_side a j).mpr m,b.val,(mem_side a b).mpr ab,
    fun e => nz (Subtype.ext e)⟩

lemma rectangle (s : OneStep G V v) (w : Witness G V v p q)
    (out : (1 : nbr G V v → ℝ) ∉ space G V v p) :
    ∃ L R I, Partition (nbr G V v) L R I ∧ changedPairs (nbr G V v) p q = cross L R := by
  let W := nbr G V v
  obtain ⟨a,b,ab,dis,rect⟩ := hollow (delta p q W) (diag _ _ _) (symm _ _ _) (nonzero w)
    (two_rows s w out)
  let L := side p q W a
  let R := side p q W b
  let I := W \ (L ∪ R)
  have ls : L ⊆ W := filter_subset _ _
  have rs : R ⊆ W := filter_subset _ _
  have lr := union_subset ls rs
  have split : Disjoint L R := by
    apply disjoint_left.mpr
    intro i l r
    let j : W := ⟨i,ls l⟩
    exact (dis j).elim ((mem_side a j).mp l) ((mem_side b j).mp r)
  have smallI : I.card ≤ 2 := by
    apply few_zeros s w a b ab (show I ⊆ W from sdiff_subset)
    intro i m
    have no := (mem_sdiff.mp m).2
    exact ⟨by_contra fun k => no (mem_union_left _ ((mem_side a i).mpr k)),
      by_contra fun k => no (mem_union_right _ ((mem_side b i).mpr k))⟩
  refine ⟨L,R,I,⟨(union_sdiff_of_subset lr).symm,split,
    disjoint_left.mpr (fun _ l m => (mem_sdiff.mp m).2 (mem_union_left _ l)),
    disjoint_left.mpr (fun _ r m => (mem_sdiff.mp m).2 (mem_union_right _ r)),
    side_big s.1 w a b ab,side_big s.1 w b a (by rwa [symm]),smallI⟩,?_⟩
  ext ⟨i,j⟩
  have form (u : i ∈ W) (t : j ∈ W) : sq (p i) (p j) ≠ sq (q i) (q j) ↔
      (i ∈ L ∧ j ∈ R) ∨ (i ∈ R ∧ j ∈ L) := by
    let x : W := ⟨i,u⟩
    let y : W := ⟨j,t⟩
    have e := rect x y
    rw [← mem_side a x,← mem_side b y,← mem_side b x,← mem_side a y,symm p q W x y] at e
    exact (ne_comm.trans sub_ne_zero.symm).trans e
  constructor
  · intro m
    obtain ⟨h,k⟩ := mem_filter.mp m
    obtain ⟨ij,lt⟩ := mem_filter.mp h
    obtain ⟨u,t⟩ := mem_product.mp ij
    have r := (form u t).mp k
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ?_,lt⟩,r⟩
    rcases r with ⟨l,r⟩|⟨r,l⟩
    · exact ⟨mem_union_left _ l,mem_union_right _ r⟩
    exact ⟨mem_union_right _ r,mem_union_left _ l⟩
  intro m
  obtain ⟨h,k⟩ := mem_filter.mp m
  have z := pairs_mono lr h
  obtain ⟨u,t⟩ := mem_product.mp (mem_filter.mp z).1
  exact mem_filter.mpr ⟨z,(form u t).mpr k⟩

end Star

/-- The remaining implication concerns only stars whose infinitesimal
edge rates admit the constant vector. -/
def ConstantBranch : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)) v, OneStep G V v →
    ∀ p q, Witness G V v p q → (1 : nbr G V v → ℝ) ∈ Star.space G V v p → Bv G V v

theorem moving_branches (c : ConstantBranch) : MovingBranches := by
  intro n G V v s p q w
  by_cases a : (1 : nbr G V v → ℝ) ∈ Star.space G V v p
  · exact .inr (c G V v s p q w a)
  exact .inl ⟨Star.plane s w a,Star.rectangle s w a⟩

end Rigidity.E3
