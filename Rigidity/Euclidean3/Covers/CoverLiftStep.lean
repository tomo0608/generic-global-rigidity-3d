module

public import Rigidity.Euclidean3.Covers.CoverLiftShell

@[expose] public section

/-! A cheap proper cover that contains each large clique in some block
can be lifted through a single elimination. This invariant allows induction
even when several external components have the same four neighbours. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.CoverLift

variable {n : ℕ} {G : Graph n} {V X : Finset (Fin n)} {v : Fin n} {L M : Blocks n}

structure Obstruction (G : Graph n) (V : Finset (Fin n)) (L : Blocks n) : Prop where
  shell : Shell V 3 L
  proper : V ∉ L
  large : ∀ X ⊆ V, 5 ≤ X.card → Clique G X → ∃ Y ∈ L, X ⊆ Y
  cost : ((edges G V \ covered L).card : ℤ) + value V L ≤ capacity V

lemma Obstruction.refute (h : Obstruction G V L) (test : CoverTest G V) : False := by
  have t := test (edges G V \ covered L) L h.shell ⟨sdiff_subset,by
    intro e he
    obtain ⟨m,out⟩ := mem_sdiff.mp he
    exact by_contra fun k => out (mem_sdiff.mpr ⟨m,k⟩)⟩
  exact h.proper (by rw [(t.2 (le_antisymm h.cost t.1)).2]; simp)

lemma nbr_clique (G : Graph n) (V : Finset (Fin n)) (v : Fin n) :
    Clique (fill G {v}) (nbr G V v) := by
  intro i hi j hj ne
  exact ⟨ne,.join (mem_singleton_self v) (.edge (mem_filter.mp hi).2.symm)
    (.edge (mem_filter.mp hj).2)⟩

lemma clique_pairs (xs : X ⊆ V) (cl : Clique G X) : pairs X ⊆ edges G V := by
  rintro ⟨i,j⟩ h
  obtain ⟨m,lt⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_product.mp m
  exact mem_filter.mpr ⟨pairs_mono xs h,cl _ a _ b lt.ne⟩

lemma large_lift (old : Obstruction (fill G {v}) (V.erase v) L)
    (keep : ∀ Y ∈ L, ∃ Z ∈ M, Y ⊆ Z)
    (add : 4 ≤ (nbr G V v).card → ∃ Z ∈ M, insert v (nbr G V v) ⊆ Z)
    (X : Finset (Fin n)) (xs : X ⊆ V) (xn : 5 ≤ X.card) (cl : Clique G X) :
    ∃ Z ∈ M, X ⊆ Z := by
  by_cases hx : v ∈ X
  · have sub : X.erase v ⊆ nbr G V v := by
      intro i hi
      obtain ⟨ne,m⟩ := mem_erase.mp hi
      exact mem_filter.mpr ⟨xs m,cl v hx i m ne.symm⟩
    obtain ⟨Z,hz,p⟩ := add (le_trans (by rw [card_erase_of_mem hx]; omega) (card_le_card sub))
    exact ⟨Z,hz,Subset.trans (by simpa [insert_erase hx] using insert_subset_insert v sub) p⟩
  have sub : X ⊆ V.erase v := fun _ hi => mem_erase.mpr ⟨fun e => hx (e ▸ hi),xs hi⟩
  obtain ⟨Y,hy,xy⟩ := old.large X sub xn
    (fun i hi j hj ne => ⟨ne,.edge (cl i hi j hj ne)⟩)
  obtain ⟨Z,hz,yz⟩ := keep Y hy
  exact ⟨Z,hz,Subset.trans xy yz⟩

lemma cover_mono (keep : ∀ Y ∈ L, ∃ Z ∈ M, Y ⊆ Z) : covered L ⊆ covered M := by
  intro e h
  obtain ⟨Y,hy,p⟩ := mem_biUnion.mp h
  obtain ⟨Z,hz,sub⟩ := keep Y (List.mem_toFinset.mp hy)
  exact mem_biUnion.mpr ⟨Z,List.mem_toFinset.mpr hz,pairs_mono sub p⟩

lemma active_edges (G : Graph n) (V : Finset (Fin n)) (v : Fin n) :
    edges G (V.erase v) ⊆ edges (fill G {v}) (V.erase v) := by
  intro e h
  obtain ⟨p,a⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨p,a.ne,.edge a⟩

lemma uncovered (keep : covered L ⊆ covered M)
    (add : pairs (insert v (nbr G V v)) ⊆ covered M) :
    edges G V \ covered M ⊆
      (edges (fill G {v}) (V.erase v) \ covered L) \ pairs (nbr G V v) := by
  rintro ⟨i,j⟩ h
  obtain ⟨m,out⟩ := mem_sdiff.mp h
  obtain ⟨p,a⟩ := mem_filter.mp m
  obtain ⟨ij,lt⟩ := mem_filter.mp p
  obtain ⟨iv,jv⟩ := mem_product.mp ij
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨active_edges _ _ _ ?_,fun t => out (keep t)⟩,
    fun t => out (add (pairs_mono (subset_insert _ _) t))⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_erase.mpr ⟨?_,iv⟩,mem_erase.mpr ⟨?_,jv⟩⟩,lt⟩,a⟩
  · rintro rfl
    exact out (add (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_insert_self _ _,mem_insert_of_mem (mem_filter.mpr ⟨jv,a⟩)⟩,lt⟩))
  rintro rfl
  exact out (add (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_insert_of_mem (mem_filter.mpr ⟨iv,a.symm⟩),mem_insert_self _ _⟩,lt⟩))

lemma cap_step (hv : v ∈ V) : capacity V = capacity (V.erase v) + 3 := by
  have := card_pos.mpr (show V.Nonempty from ⟨v,hv⟩)
  unfold capacity
  rw [card_erase_of_mem hv]
  omega

lemma low (hv : v ∈ V) (old : Obstruction (fill G {v}) (V.erase v) L)
    (small : (nbr G V v).card < 4) : Obstruction G V L := by
  refine ⟨widen old.shell (erase_subset _ _),fun m =>
    (mem_erase.mp ((old.shell.size V m).1 hv)).1 rfl,
    large_lift old (fun Y hy => ⟨Y,hy,Subset.refl _⟩) (fun h => (not_le_of_gt small h).elim),?_⟩
  have sub : edges G V \ covered L ⊆
      (edges (fill G {v}) (V.erase v) \ covered L) ∪ starAt (edges G V) v := by
    intro e he
    obtain ⟨m,out⟩ := mem_sdiff.mp he
    by_cases t : e ∈ starAt (edges G V) v
    · exact mem_union_right _ t
    have a := mem_sdiff.mpr ⟨m,t⟩
    rw [star_complement] at a
    exact mem_union_left _ (mem_sdiff.mpr ⟨active_edges _ _ _ a,out⟩)
  have le := le_trans (card_le_card sub) (card_union_le _ _)
  rw [star_card hv] at le
  rw [value_widen old.shell (erase_subset _ _),cap_step hv]
  have := old.cost
  omega

lemma absorb (hv : v ∈ V) (old : Obstruction (fill G {v}) (V.erase v) L)
    (hx : X ∈ L) (sub : nbr G V v ⊆ X) : ∃ M, Obstruction G V M := by
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hx
  let M := A ++ insert v X :: B
  have keep : ∀ Y ∈ A ++ X :: B, ∃ Z ∈ M, Y ⊆ Z := by
    intro Y h
    simp only [List.mem_append,List.mem_cons] at h
    rcases h with h|rfl|h
    · exact ⟨Y,by simp [M,h],Subset.refl _⟩
    · exact ⟨insert v Y,by simp [M],subset_insert _ _⟩
    exact ⟨Y,by simp [M,h],Subset.refl _⟩
  have ins : insert v X ∈ M := by simp [M]
  have larger := insert_subset_insert v sub
  refine ⟨M,grow_shell hv old.shell,?_,large_lift old keep (fun _ => ⟨_,ins,larger⟩),?_⟩
  · intro h
    have out : V ∉ A ++ X :: B := fun k => (mem_erase.mp ((old.shell.size V k).1 hv)).1 rfl
    simp only [M,List.mem_append,List.mem_cons] at h
    rcases h with h|eq|h
    · exact out (by simp [h])
    · have vx : v ∉ X := fun k => (mem_erase.mp ((old.shell.size X hx).1 k)).1 rfl
      have e : V.erase v = X := by rw [eq,erase_insert vx]
      exact old.proper (by rw [e]; exact hx)
    exact out (by simp [h])
  have add : pairs (insert v (nbr G V v)) ⊆ covered M := fun _ h =>
    mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr ins,pairs_mono larger h⟩
  have le := card_le_card (Subset.trans (uncovered (cover_mono keep) add) sdiff_subset)
  have val : value V M ≤ _ := grow_cost old.shell
  have := old.cost
  rw [cap_step hv]
  omega

lemma four (hv : v ∈ V) (big : 5 ≤ (V.erase v).card)
    (old : Obstruction (fill G {v}) (V.erase v) L) (size : (nbr G V v).card = 4)
    (miss : ¬ ∃ Y ∈ L, nbr G V v ⊆ Y) :
    Obstruction G V (L ++ [insert v (nbr G V v)]) := by
  let N := nbr G V v
  let X := insert v N
  let H := fill G {v}
  let U := V.erase v
  have ns : N ⊆ U := nbr_subset
  have nv : v ∉ N := fun m => (mem_erase.mp (ns m)).1 rfl
  have xn : X.card = 5 := by rw [show X = insert v N from rfl,card_insert_of_notMem nv,size]
  have vs' : vertices L ⊆ U := vs old.shell
  have sub (Y) (h : Y ⊆ U) : Y ∩ X ⊆ N := by
    intro i hi
    obtain ⟨iy,ix⟩ := mem_inter.mp hi
    exact (mem_insert.mp ix).resolve_left (mem_erase.mp (h iy)).1
  have sh : Shell V 3 (L ++ [X]) := by
    refine snoc (widen old.shell (erase_subset _ _))
      (insert_subset hv (Subset.trans ns (erase_subset _ _))) xn.ge ?_ ?_
    · intro Y hy
      have t : Y ∩ X ⊂ N :=
        ⟨sub _ (old.shell.size _ hy).1,fun s => miss ⟨Y,hy,Subset.trans s inter_subset_left⟩⟩
      have k := card_lt_card t
      change N.card = 4 at size
      omega
    rw [inter_comm]
    exact (card_le_card (sub _ vs')).trans size.le
  have keep : ∀ Y ∈ L, ∃ Z ∈ L ++ [X], Y ⊆ Z :=
    fun Y hy => ⟨Y,by simp [hy],Subset.refl _⟩
  refine ⟨sh,?_,large_lift old keep (fun _ => ⟨X,by simp [X,N],Subset.refl _⟩),?_⟩
  · intro h
    rcases List.mem_append.mp h with h|h
    · exact (mem_erase.mp ((old.shell.size V h).1 hv)).1 rfl
    have eq : V = X := List.mem_singleton.mp h
    rw [card_erase_of_mem hv,eq,xn] at big
    omega
  have charge : pairs N \ covered L ⊆ edges H U \ covered L :=
    sdiff_subset_sdiff (clique_pairs ns (nbr_clique G V v)) (Subset.refl _)
  have add : pairs X ⊆ covered (L ++ [X]) := by rw [covered_snoc]; exact subset_union_right
  have pay : edges G V \ covered (L ++ [X]) ⊆
      (edges H U \ covered L) \ (pairs N \ covered L) :=
    Subset.trans (uncovered (cover_mono keep) add) (sdiff_subset_sdiff (Subset.refl _) sdiff_subset)
  have le := card_le_card pay
  have cnt := card_sdiff_add_card_eq_card charge
  have pair := pairs_twice N
  rw [size] at pair
  have disc := card_sdiff_add_card_inter (pairs N) (covered L)
  rw [inter_comm] at disc
  have disc' := card_le_card (inter_subset_inter (Subset.refl (covered L))
    (pairs_mono (subset_insert v N)))
  change (covered L ∩ pairs N).card ≤ (covered L ∩ pairs X).card at disc'
  have val := value_snoc sh
  rw [← value_widen (shell_prefix sh).1 vs',show capacity X = 9 by unfold capacity; rw [xn]; decide] at val
  have cost : ((edges H U \ covered L).card : ℤ) + value U L ≤ capacity U := old.cost
  rw [cap_step hv]
  change ((edges G V \ covered (L ++ [X])).card : ℤ) + value V (L ++ [X]) ≤ capacity U + 3
  omega

theorem lift_step (hv : v ∈ V) (big : 5 ≤ (V.erase v).card)
    (old : Obstruction (fill G {v}) (V.erase v) L) : ∃ M, Obstruction G V M := by
  by_cases has : ∃ X ∈ L, nbr G V v ⊆ X
  · obtain ⟨X,hx,sub⟩ := has
    exact absorb hv old hx sub
  rcases lt_trichotomy (nbr G V v).card 4 with small|size|large
  · exact ⟨_,low hv old small⟩
  · exact ⟨_,four hv big old size has⟩
  exact (has (old.large _ nbr_subset large (nbr_clique G V v))).elim

theorem lift_torso {B : Finset (Fin n)} (sub : B ⊆ V) (big : 5 ≤ B.card)
    (old : Obstruction (torso G V B) B L) : ∃ M, Obstruction G V M := by
  induction V using Finset.strongInductionOn generalizing G with
  | _ V ih =>
    by_cases rev : V ⊆ B
    · obtain rfl := Subset.antisymm sub rev
      rw [torso_self] at old
      exact ⟨_,old⟩
    obtain ⟨v,hv,out⟩ := Finset.not_subset.mp rev
    have bs : B ⊆ V.erase v := fun _ h => mem_erase.mpr ⟨fun e => out (e ▸ h),sub h⟩
    have step : Obstruction (torso (fill G {v}) (V.erase v) B) B L := by
      rw [← torso_erase hv,torso_torso bs (erase_subset _ _)]
      exact old
    obtain ⟨M,h⟩ := ih _ (erase_ssubset hv) bs step
    exact lift_step hv (big.trans (card_le_card bs)) h

end Rigidity.E3.CoverLift
