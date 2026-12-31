module

public import Rigidity.Euclidean3.LocalRigidity.Matroids
public import Rigidity.Euclidean3.Stress.Stress

@[expose] public section

/-! Survey Lemma 4.8. The only external inputs to the induction are
Hendrickson's conditions and the local rank upper bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V X U : Finset (Fin n)} {A : Blocks n}

lemma pairs_twice (X : Finset (Fin n)) :
    (pairs X).card + (pairs X).card = X.card * X.card - X.card := by
  have eq : X.offDiag = pairs X ∪ (pairs X).image Prod.swap := by
    ext ⟨a,b⟩
    simp only [mem_offDiag,mem_union,mem_image,Prod.exists,Prod.swap_prod_mk,
      Prod.mk.injEq,pairs,mem_filter,mem_product]
    constructor
    · rintro ⟨ha,hb,ne⟩
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact .inl ⟨⟨ha,hb⟩,lt⟩
      exact .inr ⟨b,a,⟨⟨hb,ha⟩,lt⟩,rfl,rfl⟩
    rintro (⟨⟨ha,hb⟩,lt⟩ | ⟨x,y,⟨⟨hx,hy⟩,lt⟩,rfl,rfl⟩)
    · exact ⟨ha,hb,lt.ne⟩
    exact ⟨hy,hx,lt.ne.symm⟩
  have dj : Disjoint (pairs X) ((pairs X).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h m
    obtain ⟨⟨a,b⟩,lt,he⟩ := mem_image.mp m
    cases he
    exact (not_lt_of_ge (mem_filter.mp lt).2.le) (mem_filter.mp h).2
  rw [← offDiag_card,eq,card_union_of_disjoint dj,card_image_of_injective _ Prod.swap_injective]

lemma mem_vertices {Y : Finset (Fin n)} (ha : Y ∈ A) : Y ⊆ vertices A :=
  fun _ hi => mem_biUnion.mpr ⟨Y,List.mem_toFinset.mpr ha,hi⟩

lemma shell_prefix (sh : Shell V 3 (A ++ [X])) :
    Shell (vertices A) 3 A ∧ vertices A ⊆ V := by
  refine ⟨⟨fun Y h => ⟨mem_vertices h,(sh.size Y (by simp [h])).2⟩,
    (List.pairwise_append.mp sh.overlap).1,?_⟩,?_⟩
  · rintro P Y Q rfl
    exact sh.order P Y (Q ++ [X]) (by simp)
  intro i hi
  obtain ⟨Y,hY,mem⟩ := mem_biUnion.mp hi
  exact (sh.size Y (List.mem_append.mpr (.inl (List.mem_toFinset.mp hY)))).1 mem

lemma penalty_step (A : Blocks n) (X : Finset (Fin n)) (e : Fin n × Fin n) :
    ((multiplicity (A ++ [X]) e - 1 : ℕ) : ℤ) =
      ((multiplicity A e - 1 : ℕ) : ℤ) + if e ∈ covered A ∩ pairs X then 1 else 0 := by
  have pos : 0 < multiplicity A e ↔ e ∈ covered A := by
    simp [multiplicity,List.length_pos_iff,covered,List.filter_eq_nil_iff]
  by_cases ex : e ∈ pairs X
  · have eq : multiplicity (A ++ [X]) e = multiplicity A e + 1 := by
      simp [multiplicity,ex]
    rw [eq]
    simp only [mem_inter,ex,and_true,← pos]
    split <;> omega
  simp [multiplicity,ex]

lemma value_snoc (sh : Shell V 3 (A ++ [X])) :
    value V (A ++ [X]) + ((covered A ∩ pairs X).card : ℤ) =
      value (vertices A) A + capacity X := by
  let f (e : Fin n × Fin n) := ((multiplicity A e - 1 : ℕ) : ℤ)
  have sub := (shell_prefix sh).2
  have inside : covered A ⊆ pairs (vertices A) := by
    intro e he
    obtain ⟨Y,hY,mem⟩ := mem_biUnion.mp he
    exact pairs_mono (mem_vertices (List.mem_toFinset.mp hY)) mem
  have old : ∑ e ∈ pairs V, f e = ∑ e ∈ pairs (vertices A), f e := by
    symm
    apply sum_subset (pairs_mono sub)
    intro e _ out
    have z : (A.filter fun Y => decide (e ∈ pairs Y)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro Y hy
      simp only [decide_eq_true_eq]
      exact fun mem => out (pairs_mono (mem_vertices hy) mem)
    simp [f,multiplicity,z]
  have ss : covered A ∩ pairs X ⊆ pairs V :=
    Subset.trans inter_subset_left (Subset.trans inside (pairs_mono sub))
  have extra : (∑ e ∈ pairs V, if e ∈ covered A ∩ pairs X then (1 : ℤ) else 0) =
      ((covered A ∩ pairs X).card : ℤ) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ss]
    simp
  unfold value
  simp_rw [penalty_step]
  rw [sum_add_distrib,extra, List.map_append,List.sum_append]
  unfold f at old
  rw [old]
  simp only [List.map_singleton,List.sum_singleton]
  ring


lemma four_boundary (hc : Conn G V 4) (emp : A ≠ []) (sh : Shell V 3 (A ++ [X]))
    (cov : edges G V ⊆ covered (A ++ [X])) :
    (X ∩ vertices A).card = 4 ∧ X ∪ vertices A = V := by
  let U := vertices A
  let S := X ∩ U
  obtain ⟨xs,xn⟩ := sh.size X (by simp)
  obtain ⟨prefixSh,us⟩ := shell_prefix sh
  have un : 5 ≤ U.card :=
    le_trans (prefixSh.size _ (List.head_mem emp)).2 (card_le_card (mem_vertices (List.head_mem emp)))
  refine ⟨le_antisymm (sh.order A X [] rfl) ?_,Subset.antisymm (union_subset xs us) ?_⟩
  · by_contra! small
    change S.card < 4 at small
    obtain ⟨a,ha,na⟩ := Finset.not_subset.mp (show ¬ X ⊆ S from
      fun h => by have := card_le_card h; omega)
    obtain ⟨b,hb,nb⟩ := Finset.not_subset.mp (show ¬ U ⊆ S from
      fun h => by have := card_le_card h; omega)
    have av : a ∈ V \ S := mem_sdiff.mpr ⟨xs ha,na⟩
    have bv : b ∈ V \ S := mem_sdiff.mpr ⟨us hb,nb⟩
    have path := hc.2 S (Subset.trans inter_subset_left xs) small a av b bv
    apply nb
    refine mem_inter.mpr ⟨path.stays av bv ha ?_,hb⟩
    intro i hi j hj adj ix
    obtain ⟨Y,hy,iy,jy⟩ := adj_in_cover cov (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 adj
    rcases List.mem_append.mp hy with t | t
    · exact ((mem_sdiff.mp hi).2 (mem_inter.mpr ⟨ix,mem_vertices t iy⟩)).elim
    rwa [← List.mem_singleton.mp t]
  intro i hi
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (hc.degree hi))
  obtain ⟨hj,adj⟩ := mem_filter.mp hj
  obtain ⟨Y,hy,iy,_⟩ := adj_in_cover cov hi hj adj
  rcases List.mem_append.mp hy with t | t
  · exact mem_union_right _ (mem_vertices t iy)
  exact mem_union_left _ (by rwa [← List.mem_singleton.mp t])

lemma outside_path (cov : edges G V ⊆ covered (A ++ [X]))
    {i j} (path : Via G (V \ vertices A) i j) (hi : i ∈ V)
    (hj : j ∈ V \ vertices A) (all : X ∪ vertices A = V) : i ∈ X := by
  induction path with
  | refl =>
    exact (mem_union.mp (all.symm ▸ hi : _ ∈ X ∪ vertices A)).resolve_right (mem_sdiff.mp hj).2
  | edge e =>
    obtain ⟨Y,hy,iy,jy⟩ := adj_in_cover cov hi (mem_sdiff.mp hj).1 e
    rcases List.mem_append.mp hy with t | t
    · exact ((mem_sdiff.mp hj).2 (mem_vertices t jy)).elim
    rwa [← List.mem_singleton.mp t]
  | join hk _ _ left _ => exact left hi hk

lemma leftover_subset (cov : edges G V ⊆ covered (A ++ [X])) (all : X ∪ vertices A = V) :
    edges (torso G V (vertices A)) (vertices A) \ covered A ⊆
      pairs (X ∩ vertices A) \ covered A := by
  rintro ⟨i,j⟩ he
  obtain ⟨mem,out⟩ := mem_sdiff.mp he
  obtain ⟨pair,ne,path⟩ := mem_filter.mp mem
  obtain ⟨ij,lt⟩ := mem_filter.mp pair
  obtain ⟨hi,hj⟩ := mem_product.mp ij
  have iv : i ∈ V := all ▸ mem_union_right _ hi
  have jv : j ∈ V := all ▸ mem_union_right _ hj
  have both : i ∈ X ∧ j ∈ X := by
    cases path with
    | refl => contradiction
    | edge e =>
      obtain ⟨Y,hy,iy,jy⟩ := adj_in_cover cov iv jv e
      rcases List.mem_append.mp hy with t | t
      · exact (out (mem_biUnion.mpr ⟨Y,List.mem_toFinset.mpr t,
          mem_filter.mpr ⟨mem_product.mpr ⟨iy,jy⟩,lt⟩⟩)).elim
      rw [← List.mem_singleton.mp t]; exact ⟨iy,jy⟩
    | join hk a b =>
      exact ⟨outside_path cov a iv hk all,outside_path cov b.symm jv hk all⟩
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_inter.mpr ⟨both.1,hi⟩,mem_inter.mpr ⟨both.2,hj⟩⟩,lt⟩,out⟩

lemma leftover_cost (sh : Shell V 3 (A ++ [X])) (cov : edges G V ⊆ covered (A ++ [X]))
    (eq : value V (A ++ [X]) = capacity V) (sz : (X ∩ vertices A).card = 4)
    (all : X ∪ vertices A = V) :
    ((edges (torso G V (vertices A)) (vertices A) \ covered A).card : ℤ) +
      value (vertices A) A ≤ capacity (vertices A) := by
  have sub : covered A ∩ pairs X ⊆ pairs (X ∩ vertices A) := by
    rintro ⟨i,j⟩ he
    obtain ⟨cov',pair⟩ := mem_inter.mp he
    obtain ⟨Y,hy,iy⟩ := mem_biUnion.mp cov'
    have uv := pairs_mono (mem_vertices (List.mem_toFinset.mp hy)) iy
    simp only [pairs,mem_filter,mem_product,mem_inter] at pair uv ⊢
    exact ⟨⟨⟨pair.1.1,uv.1.1⟩,⟨pair.1.2,uv.1.2⟩⟩,pair.2⟩
  have le := card_le_card (leftover_subset cov all)
  have le' := card_le_card (show covered A ∩ pairs X ⊆ pairs (X ∩ vertices A) ∩ covered A
    from subset_inter sub inter_subset_left)
  have h := card_sdiff_add_card_inter (pairs (X ∩ vertices A)) (covered A)
  have c := pairs_twice (X ∩ vertices A)
  rw [sz] at c
  have h' := card_union_add_card_inter X (vertices A)
  rw [all,sz] at h'
  have val := value_snoc sh
  rw [eq] at val
  unfold capacity at val ⊢
  omega


theorem cover_necessary (hend : Source.hendrickson) (loc : LocalCoverBound)
    (size : 5 ≤ V.card) (hg : GGR G V) : CoverTest G V := by
  induction V using Finset.strongInductionOn generalizing G
  rename_i V ih
  obtain ⟨hc,rr⟩ := hend G V size hg
  apply (cover_iff_no_obstruction loc size rr).mpr
  rintro ⟨L,many,sh,cov,eq⟩
  induction L using List.reverseRecOn with
  | nil => simp at many
  | append_singleton A X _ =>
    have ne : A ≠ [] := by rintro rfl; simp at many
    obtain ⟨sz,all⟩ := four_boundary hc ne sh cov
    obtain ⟨shA,sub⟩ := shell_prefix sh
    have un : 5 ≤ (vertices A).card := le_trans
      (shA.size _ (List.head_mem ne)).2 (card_le_card (mem_vertices (List.head_mem ne)))
    have strict : vertices A ⊂ V := by
      refine ⟨sub,fun rev => ?_⟩
      obtain ⟨xs,xn⟩ := sh.size X (by simp)
      rw [inter_eq_left.mpr (Subset.trans xs rev)] at sz
      omega
    let H := torso G V (vertices A)
    let F := edges H (vertices A) \ covered A
    have co : Covers H (vertices A) F A :=
      ⟨sdiff_subset,fun e he => by
        obtain ⟨m,o⟩ := mem_sdiff.mp he
        exact by_contra fun out => o (mem_sdiff.mpr ⟨m,out⟩)⟩
    have test := ih _ strict un (hg.torso sub) F A shA co
    have singleton := (test.2 (le_antisymm (leftover_cost sh cov eq sz all) test.1)).2
    have t := (List.pairwise_append.mp sh.overlap).2.2 (vertices A)
      ((congrArg (fun B => vertices A ∈ B) singleton).mpr (List.mem_singleton_self _)) X (List.mem_singleton_self _)
    rw [inter_comm] at t
    omega

theorem survey48_of_hendrickson (hend : Source.hendrickson) (loc : LocalCoverBound) :
    Source.survey48 := by
  intro n G V hn hg F L sh cov eq
  obtain ⟨e,l⟩ := (cover_necessary hend loc hn hg F L sh cov).2 eq
  exact ⟨e,by simp [l]⟩

end Rigidity.E3
