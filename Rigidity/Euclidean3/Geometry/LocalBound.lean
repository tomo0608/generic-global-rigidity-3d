module

public import Rigidity.Euclidean3.Geometry.Equality

@[expose] public section

/-! Local upper bounds for shellable covers use only the circuit axiom on
five vertices and submodularity. Maximality plays no role. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V X Y : Finset (Fin n)} {F D : Pairs n} {r : PairRank n}

lemma pairs_inter (X Y : Finset (Fin n)) : pairs X ∩ pairs Y = pairs (X ∩ Y) := by
  ext ⟨a,b⟩
  simp only [pairs,mem_filter,mem_product,mem_inter]
  tauto

lemma K5Matroid.small (m : K5Matroid V r) (size : 5 ≤ V.card)
    (xs : X ⊆ V) (xn : X.card ≤ 4) (sub : F ⊆ pairs X) : r F = F.card := by
  obtain ⟨Y,xy,ys,yn⟩ := exists_subsuperset_card_eq xs (by omega : X.card ≤ 5) size
  apply (m.circuit _ ys yn).2
  refine ⟨Subset.trans sub (pairs_mono xy),fun rev => ?_⟩
  have h := card_le_card (Subset.trans rev sub)
  have a := pairs_twice X
  have b := pairs_twice Y
  rw [yn] at b
  interval_cases X.card <;> omega

lemma K5Matroid.add_complete (m : K5Matroid V r) (fs : F ⊆ pairs V)
    (ys : Y ⊆ V) (yn : Y.card = 5) (e : Fin n × Fin n) (he : e ∈ pairs Y)
    (h : (pairs Y).erase e ⊆ F) : r (insert e F) ≤ r F := by
  by_cases mem : e ∈ F
  · rw [insert_eq_of_mem mem]
  have eq : F ∩ pairs Y = (pairs Y).erase e := by
    refine Subset.antisymm ?_ (subset_inter h (erase_subset _ _))
    intro x hx
    exact mem_erase.mpr ⟨fun eq => mem (eq ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have sub : insert e F ⊆ F ∪ pairs Y := insert_subset (mem_union_right _ he) subset_union_left
  obtain ⟨dep,ind⟩ := m.circuit _ ys yn
  have sm := m.submod F fs _ (pairs_mono ys)
  rw [eq,ind _ (erase_ssubset he),card_erase_of_mem he] at sm
  exact le_trans (m.mono _ _ sub (union_subset fs (pairs_mono ys))) (by omega)

lemma K5Matroid.extend_triangle (m : K5Matroid V r) {a : Fin n} (av : a ∈ V)
    (ax : a ∉ X) (xs : X ⊆ V) (ts : Y ⊆ X) (tn : Y.card = 3)
    (sub : pairs X ∪ pairs (insert a Y) ⊆ F) (fs : F ⊆ pairs (insert a X)) :
    r F ≤ r (pairs X ∪ pairs (insert a Y)) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases rev : F ⊆ pairs X ∪ pairs (insert a Y)
    · rw [Subset.antisymm rev sub]
    obtain ⟨⟨i,j⟩,mem,out⟩ := Finset.not_subset.mp rev
    obtain ⟨ij,lt⟩ := mem_filter.mp (fs mem)
    obtain ⟨hi,hj⟩ := mem_product.mp ij
    have construction (u) (hu : u ∈ X) (ny : u ∉ Y) (ends : (i = a ∧ j = u) ∨ (j = a ∧ i = u)) :
        r F ≤ r (pairs X ∪ pairs (insert a Y)) := by
      let Z := insert a (insert u Y)
      have zs : Z ⊆ V := insert_subset av (insert_subset (xs hu) (Subset.trans ts xs))
      have az : a ∉ insert u Y := fun h => ax (insert_subset hu ts h)
      have zn : Z.card = 5 := by
        unfold Z
        rw [card_insert_of_notMem az,card_insert_of_notMem ny,tn]
      have em : (i,j) ∈ pairs Z := by
        refine mem_filter.mpr ⟨mem_product.mpr ?_,lt⟩
        rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Z]
      have base : pairs X ∪ pairs (insert a Y) ⊆ F.erase (i,j) := by
        intro e he
        exact mem_erase.mpr ⟨fun eq => out (eq ▸ he),sub he⟩
      have other : (pairs Z).erase (i,j) ⊆ F.erase (i,j) := by
        rintro ⟨b,c⟩ h
        obtain ⟨ne,pair⟩ := mem_erase.mp h
        obtain ⟨bc,ord⟩ := mem_filter.mp pair
        obtain ⟨hb,hc⟩ := mem_product.mp bc
        apply base
        simp only [mem_union,pairs,mem_filter,mem_product,ord,and_true,mem_insert]
        have same : ¬ ((b = a ∧ c = u) ∨ (c = a ∧ b = u)) := by
          change b < c at ord
          change i < j at lt
          rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
            rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact ne rfl | omega
        simp only [Z,mem_insert] at hb hc
        have tb : b ∈ Y → b ∈ X := @ts b
        have tc : c ∈ Y → c ∈ X := @ts c
        have ub : b = u → b ∈ X := fun h => h.symm ▸ hu
        have uc : c = u → c ∈ X := fun h => h.symm ▸ hu
        rcases hb with h | h | h <;> rcases hc with k | k | k
        · exact .inr ⟨.inl h,.inl k⟩
        · exact (same (.inl ⟨h,k⟩)).elim
        · exact .inr ⟨.inl h,.inr k⟩
        · exact (same (.inr ⟨k,h⟩)).elim
        · exact .inl ⟨ub h,uc k⟩
        · exact .inl ⟨ub h,tc k⟩
        · exact .inr ⟨.inr h,.inl k⟩
        · exact .inl ⟨tb h,uc k⟩
        exact .inl ⟨tb h,tc k⟩
      have le := m.add_complete (Subset.trans (erase_subset _ _) (Subset.trans fs
        (pairs_mono (insert_subset av xs)))) zs zn _ em other
      rw [insert_erase mem] at le
      exact le.trans (ih _ (erase_ssubset mem) base (Subset.trans (erase_subset _ _) fs))
    have nx : ¬ (i ∈ X ∧ j ∈ X) :=
      fun h => out (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr h,lt⟩))
    have ny : ¬ (i ∈ insert a Y ∧ j ∈ insert a Y) :=
      fun h => out (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr h,lt⟩))
    change i < j at lt
    rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
    · exact (lt.ne (hi.trans hj.symm)).elim
    · exact construction j hj (fun h => ny ⟨mem_insert.mpr (.inl hi),mem_insert_of_mem h⟩)
        (.inl ⟨hi,rfl⟩)
    · exact construction i hi (fun h => ny ⟨mem_insert_of_mem h,mem_insert.mpr (.inl hj)⟩)
        (.inr ⟨hj,rfl⟩)
    exact (nx ⟨hi,hj⟩).elim


lemma K5Matroid.clique_upper (m : K5Matroid V r) (size : 5 ≤ V.card)
    (xs : X ⊆ V) (xn : 4 ≤ X.card) : (r (pairs X) : ℤ) ≤ capacity X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases four : X.card = 4
    · have b := m.bound _ (pairs_mono xs)
      have t := pairs_twice X
      rw [four] at t
      unfold capacity
      omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
    let U := X.erase a
    have un : U.card = X.card - 1 := card_erase_of_mem ha
    have us : U ⊆ X := erase_subset _ _
    obtain ⟨T,ts,tn⟩ := exists_subset_card_eq (by omega : 3 ≤ U.card)
    have au : a ∉ U := by simp [U]
    have at' : a ∉ T := fun h => au (ts h)
    have ax : insert a T ⊆ X := insert_subset ha (Subset.trans ts us)
    have eq : U ∩ insert a T = T := by
      refine Subset.antisymm ?_ (subset_inter ts (subset_insert _ _))
      intro i hi
      obtain ⟨mem,h⟩ := mem_inter.mp hi
      exact (mem_insert.mp h).resolve_left fun e => au (e ▸ mem)
    have sub := Subset.trans us xs
    have ih' := ih U (erase_ssubset ha) sub (by omega)
    have le := m.extend_triangle (xs ha) au sub ts tn
      (union_subset (pairs_mono us) (pairs_mono ax))
      (show pairs X ⊆ pairs (insert a U) by rw [show insert a U = X from insert_erase ha])
    have sm := m.submod _ (pairs_mono sub) _ (pairs_mono (Subset.trans ax xs))
    rw [pairs_inter,eq,m.small size (Subset.trans ts sub) (by omega) (Subset.refl _)] at sm
    have bt := m.bound _ (pairs_mono (Subset.trans ax xs))
    have tc := pairs_twice T
    have ac := pairs_twice (insert a T)
    rw [card_insert_of_notMem at',tn] at ac
    rw [tn] at tc
    unfold capacity at ih' ⊢
    omega

lemma covered_subset {A : Blocks n} : covered A ⊆ pairs (vertices A) := by
  intro e he
  obtain ⟨Y,hY,mem⟩ := mem_biUnion.mp he
  exact pairs_mono (mem_vertices (List.mem_toFinset.mp hY)) mem

lemma K5Matroid.shell_bound (m : K5Matroid V r) (size : 5 ≤ V.card)
    {L : Blocks n} (sh : Shell X 3 L) (xs : X ⊆ V) :
    covered L ⊆ pairs V ∧ (r (covered L) : ℤ) ≤ value X L := by
  induction L using List.reverseRecOn generalizing X with
  | nil =>
    have z := m.bound ∅ (empty_subset _)
    simp only [card_empty,Nat.le_zero] at z
    simp [covered,value,multiplicity,z]
  | append_singleton A Y ih =>
    obtain ⟨sa,va⟩ := shell_prefix sh
    obtain ⟨asy,an⟩ := ih sa (Subset.trans va xs)
    obtain ⟨ys,yn⟩ := sh.size Y (by simp)
    have yv := Subset.trans ys xs
    have sm := m.submod _ asy _ (pairs_mono yv)
    have sub : covered A ∩ pairs Y ⊆ pairs (Y ∩ vertices A) := by
      rw [inter_comm Y,← pairs_inter]
      exact inter_subset_inter covered_subset (Subset.refl _)
    rw [m.small size (Subset.trans inter_subset_left yv) (sh.order A Y [] rfl) sub] at sm
    have le := m.clique_upper size yv (by omega)
    have eq := value_snoc sh
    rw [covered_snoc]
    exact ⟨union_subset asy (pairs_mono yv),by omega⟩

theorem local_bound_of_circuits
    (mat : ∀ {n} (V : Finset (Fin n)), K5Matroid V (euclideanRank V)) :
    LocalCoverBound := by
  intro n G V F L size sh co
  have m := mat V
  obtain ⟨sub,b⟩ := m.shell_bound size sh (Subset.refl V)
  have ev : edges G V ⊆ pairs V := filter_subset _ _
  have fs := Subset.trans co.1 ev
  have ef : edges G V ⊆ covered L ∪ F := by
    intro e he
    by_cases mem : e ∈ F
    · exact mem_union_right _ mem
    exact mem_union_left _ (co.2 (mem_sdiff.mpr ⟨he,mem⟩))
  have le := m.mono _ _ ef (union_subset sub fs)
  rw [euclideanRank_edges] at le
  have sm := m.submod _ sub _ fs
  have z := m.bound _ fs
  omega

theorem survey48_of_circuits (hend : Source.hendrickson)
    (mat : ∀ {n} (V : Finset (Fin n)), K5Matroid V (euclideanRank V)) :
    Source.survey48 :=
  survey48_of_hendrickson hend (local_bound_of_circuits mat)

end Rigidity.E3
