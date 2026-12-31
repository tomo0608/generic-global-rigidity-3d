module

public import Rigidity.Euclidean3.Elimination.Freedom
public import Rigidity.Euclidean3.Covers.Shared

@[expose] public section

/-! On deleting a vertex, a rigid remainder permits an arbitrary competitor
only if its neighbours are a common affine image, with the vertex itself
obeying the same formula. This uses the reverse differential inclusion. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {p q u : Config n 3} {v : Fin n}

def FixedAt (G : Graph n) (V : Finset (Fin n)) (p u : Config n 3) :=
  ∀ i ∈ V, ∀ j ∈ V, G.Adj i j → vel p u i j = 0

lemma fixed_flex (s : W ⊆ V) :
    FixedAt G W p u ↔ u ∈ flex V p (edges G W) := by
  rw [mem_flex (Subset.trans (show edges G W ⊆ pairs W from filter_subset _ _) (pairs_mono s))]
  constructor
  · intro h e m
    obtain ⟨k,a⟩ := mem_filter.mp m
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp k).1
    exact h _ i _ j a
  intro h i hi j hj a
  rcases lt_or_gt_of_ne a.ne with l|l
  · exact h (i,j) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,l⟩,a⟩)
  rw [vel_comm]
  exact h (j,i) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,l⟩,a.symm⟩)

theorem Rigid.fixed (rig : Rigid G W) (size : 5 ≤ V.card) (ws : W ⊆ V)
    (wn : 4 ≤ W.card) (hp : AlgebraicGeneric p) (he : Equivalent (restrict G W) 2 p q)
    (motion : FixedAt G W q u) {i j} (hi : i ∈ W) (hj : j ∈ W) : vel q u i j = 0 := by
  have eq : restrict (graphOf (edges G W)) V = restrict G W := by
    rw [graphOf_edges]
    ext a b
    exact ⟨fun h => h.2.2,fun h => ⟨ws h.1,ws h.2.1,h⟩⟩
  have lo : Module.finrank ℝ (flex V q (edges G W)) ≤
      Module.finrank ℝ (flex V q (pairs W)) := by
    have k := (rowMap (restrict (graphOf (edges G W)) V) 2 q).finrank_range_add_finrank_ker
    have d := (rowMap (restrict (graphOf (pairs W)) V) 2 q).finrank_range_add_finrank_ker
    have b := at_generic hp q (restrict (graphOf (pairs W)) V)
    have a := clique_rank size ws wn
    rw [euclideanRank,rank_at_generic hp] at a
    have m := rig.2
    rw [rank_at_generic hp,rowRank,differential_image hp he] at m
    unfold rowRank at b a
    have ml := (congrArg (fun H : Graph n => rowRank H 2 q) eq).trans m
    change rowRank (restrict (graphOf (edges G W)) V) 2 q = _ at ml
    unfold rowRank at ml
    unfold flex
    omega
  have s := flex_anti (p := q) (show edges G W ⊆ pairs W from filter_subset _ _) (pairs_mono ws)
  have z := Submodule.eq_of_le_of_finrank_eq s (le_antisymm (Submodule.finrank_mono s) lo)
  exact clique_flex ws (show u ∈ flex V q (pairs W) by rw [z]; exact (fixed_flex ws).mp motion) hi hj

lemma extend_fixed (hp : AlgebraicGeneric p) (hv : v ∈ V) (size : 5 ≤ V.card)
    (mov : ∀ i ∈ V.erase v, ∀ j ∈ V.erase v, vel p u i j = 0) :
    ∃ z : Point 3, ∀ i ∈ V.erase v, vel p u i v = (p i - p v) ⬝ᵥ z := by
  let W := V.erase v
  have ws : W ⊆ V := erase_subset _ _
  have out : v ∉ W := notMem_erase _ _
  have sz : W.card = V.card - 1 := card_erase_of_mem hv
  obtain ⟨Y,ys,yn⟩ := exists_subset_card_eq (by omega : 3 ≤ W.card)
  let e := (equivFinOfCardEq yn).symm
  let f := fun i => (e i).val
  have h (i) : f i ∈ W := ys (e i).property
  have unit := frame_unit hp v f (fun _ _ t => e.injective (Subtype.ext t))
    (fun i t => out (t ▸ h i))
  obtain ⟨z,a⟩ := mulVec_surjective_iff_isUnit.mpr unit (fun i => vel p u (f i) v)
  let w := fun i => if i = v then u i + z else u i
  have corr (i) (m : i ∈ W) : vel p w i v = vel p u i v - (p i - p v) ⬝ᵥ z := by
    have k : i ≠ v := fun t => out (t ▸ m)
    simp only [w,k,if_false,if_true,vel,dotProduct_sub,dotProduct_add]
    ring
  have old (i) (m : i ∈ W) (j) (k : j ∈ W) : vel p w i j = 0 := by
    simpa [w,vel,(mem_erase.mp m).1,(mem_erase.mp k).1] using mov i m j k
  have bar (i) (m : i ∈ Y) : vel p w i v = 0 := by
    obtain ⟨r,t⟩ := e.surjective ⟨i,m⟩
    have k : (p (f r) - p v) ⬝ᵥ z = vel p u (f r) v := congrFun a r
    rw [show f r = i from congrArg Subtype.val t] at k
    rw [corr _ (ys m),k,sub_self]
  let P := pairs W ∪ pairs (insert v Y)
  have ps : P ⊆ pairs V := union_subset (pairs_mono ws)
    (pairs_mono (insert_subset hv (Subset.trans ys ws)))
  have mem : w ∈ flex V p P := by
    apply (mem_flex ps).mpr
    rintro ⟨i,j⟩ m
    change vel p w i j = 0
    rcases mem_union.mp m with l|l
    · obtain ⟨i',j'⟩ := mem_product.mp (mem_filter.mp l).1
      exact old i i' j j'
    obtain ⟨i',j'⟩ := mem_product.mp (mem_filter.mp l).1
    change i ∈ insert v Y at i'
    change j ∈ insert v Y at j'
    rcases mem_insert.mp i' with rfl|iy
    · rcases mem_insert.mp j' with rfl|jy
      · simp [vel]
      rw [vel_comm]; exact bar j jy
    rcases mem_insert.mp j' with rfl|jy
    · exact bar i iy
    exact old _ (ys iy) _ (ys jy)
  have full : w ∈ flex V p (pairs V) := by
    have le := (euclidean_matroid V).extend_triangle hv out ws ys yn ps
      (by rw [show insert v W = V from insert_erase hv])
    exact by_contra fun hn => not_le_of_gt (rank_strict hp ps (Subset.refl _) mem hn) le
  refine ⟨z,fun i m => sub_eq_zero.mp ?_⟩
  rw [← corr _ m]
  exact clique_flex (Subset.refl _) full (ws m) hv


theorem star_affine (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (hv : v ∈ V) (size : 5 ≤ V.card) (rig : Rigid G (V.erase v)) (k : Fin 3) :
    ∃ z : Point 3, ∀ i ∈ nbr G V v, q i k - q v k = (p i - p v) ⬝ᵥ z := by
  let b : Config n 3 := fun i => if i = v then -(Pi.single k 1) else 0
  have m : rowMap (restrict G V) 2 q b ∈ LinearMap.range (rowMap (restrict G V) 2 p) := by
    rw [differential_image hp he]
    exact ⟨b,rfl⟩
  obtain ⟨u,eq⟩ := m
  have same (i j) (a : (restrict G V).Adj i j) : vel p u i j = vel q b i j := by
    have aux (x y) (h : (restrict G V).Adj x y) (lt : x < y) : vel p u x y = vel q b x y := by
      let e : Edge (restrict G V) := ⟨(x,y),lt,h⟩
      exact (eval_row e p u).symm.trans ((congrFun eq e).trans (eval_row e q b))
    rcases lt_or_gt_of_ne a.ne with l|l
    · exact aux _ _ a l
    rw [vel_comm,vel_comm q]
    exact aux _ _ a.symm l
  have fixed : FixedAt G (V.erase v) p u := by
    intro i hi j hj adj
    rw [same _ _ ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,adj⟩]
    simp [vel,b,(mem_erase.mp hi).1,(mem_erase.mp hj).1]
  have sz : 4 ≤ (V.erase v).card := by rw [card_erase_of_mem hv]; omega
  obtain ⟨z,a⟩ := extend_fixed hp hv size (u := u)
    (fun _ i _ j => rig.fixed size (erase_subset _ _) sz hp (fun _ _ _ => rfl) fixed i j)
  refine ⟨z,fun i mi => ?_⟩
  obtain ⟨iv,adj⟩ := mem_filter.mp mi
  rw [← a i (nbr_subset mi),same _ _ ⟨iv,hv,adj.symm⟩]
  simp [vel,b,adj.ne.symm]

lemma gram_sq (x y z : Point 3) : sq x y = sq x z + sq y z - 2 * ((x-z) ⬝ᵥ (y-z)) := by
  simp only [sq,measure_sq,dotProduct,Pi.sub_apply,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

theorem affine_delta (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (hv : v ∈ V) (size : 5 ≤ V.card) (rig : Rigid G (V.erase v)) {j} (hj : j ∈ nbr G V v) :
    ∃ z : Point 3, ∀ i ∈ nbr G V v, sq (q i) (q j) - sq (p i) (p j) = (p i - p v) ⬝ᵥ z := by
  choose u a using star_affine hp he hv size rig
  have d (i) (m : i ∈ nbr G V v) : sq (p i) (p v) = sq (q i) (q v) :=
    he _ _ ⟨(mem_filter.mp m).1,hv,(mem_filter.mp m).2.symm⟩
  refine ⟨(2:ℝ) • ((p j - p v) - ∑ k, (q j k - q v k) • u k),fun i hi => ?_⟩
  have b : (p i - p v) ⬝ᵥ (∑ k, (q j k - q v k) • u k) = (q i - q v) ⬝ᵥ (q j - q v) := by
    simp only [Fin.sum_univ_three,dotProduct_add,dotProduct_smul,← a _ i hi]
    simp only [smul_eq_mul,dotProduct,Pi.sub_apply,Fin.sum_univ_three]
    ring
  rw [gram_sq _ _ (q v),gram_sq (p i) _ (p v),d i hi,d j hj,dotProduct_smul,
    dotProduct_sub (p i - p v) (p j - p v),b,smul_eq_mul]
  ring

end Rigidity.E3
