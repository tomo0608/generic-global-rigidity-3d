module

public import Rigidity.Euclidean3.LocalRigidity.CircuitCore

@[expose] public section

/-! In a three-dimensional rigidity circuit every active vertex has at
least four neighbours, and some active vertex has four or five. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {V : Finset (Fin n)} {C F : Pairs n} {v w : Fin n} {e : Fin n × Fin n}

lemma circuit_degree (cs : C ⊆ pairs V)
    (cyc : ∀ f ∈ C, euclideanRank V (C.erase f) = euclideanRank V C)
    (hv : v ∈ V) (hw : w ∈ nbr (graphOf C) V v) : 4 ≤ (nbr (graphOf C) V v).card := by
  by_contra! few
  obtain ⟨m,a⟩ := mem_filter.mp hw
  have ec := pair_edge hv m a
  rw [Flat.graph_edges cs] at ec
  have out : v ∉ nbr (graphOf C) V v := fun h => (mem_filter.mp h).2.ne rfl
  obtain ⟨p,hp,z,hz⟩ := small_radial out (by omega) (fun i => if i = w then 1 else 0)
  let u : Config n 3 := fun i => if i = v then -z else 0
  have fit (i) (hi : i ∈ nbr (graphOf C) V v) :
      vel p u i v = if i = w then 1 else 0 := by
    have ne : i ≠ v := (mem_filter.mp hi).2.ne.symm
    simpa [vel,u,ne] using hz i hi
  have fix : u ∈ flex V p (C.erase (pairOf v w)) := by
    apply (mem_flex (Subset.trans (erase_subset _ _) cs)).mpr
    rintro ⟨i,j⟩ h
    obtain ⟨ne,k⟩ := mem_erase.mp h
    obtain ⟨s,l⟩ := mem_filter.mp (cs k)
    obtain ⟨iv,jv⟩ := mem_product.mp s
    change i < j at l
    have adj : (graphOf C).Adj i j := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨l.ne,.inl k⟩
    change vel p u i j = 0
    by_cases h : i = v
    · subst i
      rw [vel_comm,fit j (mem_filter.mpr ⟨jv,adj⟩),if_neg]
      rintro rfl
      exact ne (by simp [pairOf,min_eq_left l.le,max_eq_right l.le])
    by_cases t : j = v
    · subst j
      rw [fit i (mem_filter.mpr ⟨iv,adj.symm⟩),if_neg]
      rintro rfl
      exact ne (by simp [pairOf,min_eq_right l.le,max_eq_left l.le])
    simp [vel,u,h,t]
  apply (cyc _ ec).not_lt
  apply rank_strict hp (erase_subset _ _) cs fix
  intro h
  have b := (mem_flex cs).mp h _ ec
  have k : vel p u w v = 1 := by simpa using fit w hw
  rcases lt_or_gt_of_ne a.ne with l|l
  · rw [vel_comm] at k
    simp [pairOf,min_eq_left l.le,max_eq_right l.le,k] at b
  simp [pairOf,min_eq_right l.le,max_eq_left l.le,k] at b

lemma circuit_low (cs : C ⊆ pairs V) (ne : C.Nonempty)
    (cnt : euclideanRank V C + 1 = C.card)
    (cyc : ∀ f ∈ C, euclideanRank V (C.erase f) = euclideanRank V C) :
    ∃ v ∈ V, 4 ≤ (nbr (graphOf C) V v).card ∧ (nbr (graphOf C) V v).card ≤ 5 ∧
      rank (graphOf C) V ≤ rank (graphOf C) (V.erase v) + 4 := by
  let W := V.filter fun i => (starAt C i).Nonempty
  have ws : W ⊆ V := filter_subset _ _
  have cw : C ⊆ pairs W := by
    intro e h
    obtain ⟨p,l⟩ := mem_filter.mp (cs h)
    obtain ⟨a,b⟩ := mem_product.mp p
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨a,e,mem_filter.mpr ⟨h,.inl rfl⟩⟩,
       mem_filter.mpr ⟨b,e,mem_filter.mpr ⟨h,.inr rfl⟩⟩⟩,l⟩
  have eq := Flat.graph_edges cs
  have deg (i) (hi : i ∈ W) : (starAt C i).card = (nbr (graphOf C) V i).card := by
    simpa only [eq] using star_card (G := graphOf C) (ws hi)
  have four (i) (hi : i ∈ W) : 4 ≤ (starAt C i).card := by
    have p := card_pos.mpr (mem_filter.mp hi).2
    rw [deg i hi] at p ⊢
    obtain ⟨w,h⟩ := card_pos.mp p
    exact circuit_degree cs cyc (ws hi) h
  obtain ⟨e,he⟩ := ne
  have a := (mem_product.mp (mem_filter.mp (cw he)).1).1
  have size : 5 ≤ W.card := by
    have k := four _ a
    rw [show (starAt C e.1).card = (nbr (graphOf C) W e.1).card by
      simpa only [Flat.graph_edges cw] using star_card (G := graphOf C) a] at k
    have t := k.trans (card_le_card (show nbr (graphOf C) W e.1 ⊆ W.erase e.1 from nbr_subset))
    rw [card_erase_of_mem a] at t
    omega
  have low : ∃ v ∈ W, (starAt C v).card ≤ 5 := by
    by_contra! h
    have sum : ∑ _ ∈ W, 6 ≤ ∑ i ∈ W, (starAt C i).card :=
      sum_le_sum (fun i hi => h i hi)
    rw [star_total cw,sum_const,smul_eq_mul] at sum
    have k := rank_inc cw (pairs_mono ws)
    rw [clique_rank (size.trans (card_le_card ws)) ws (by omega)] at k
    omega
  obtain ⟨v,hv,lo⟩ := low
  refine ⟨v,ws hv,(deg v hv) ▸ four v hv,(deg v hv) ▸ lo,?_⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp hv).2
  have st : starAt C v ⊆ C := filter_subset _ _
  have sub : C \ starAt C v ⊆ C.erase f := fun i h =>
    mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp h).2 hf,(mem_sdiff.mp h).1⟩
  have z := (euclidean_matroid V).rank_step (Subset.trans (erase_subset f C) cs) sub
  rw [cyc f (st hf)] at z
  have id : euclideanRank V (C \ starAt C v) = rank (graphOf C) (V.erase v) := by
    have t := star_complement (graphOf C) V v
    rw [eq] at t
    rw [t,rank_inside (erase_subset _ _)]
  have d := card_sdiff_add_card_eq_card sub
  rw [card_erase_of_mem (st hf)] at d
  have t := card_sdiff_add_card_eq_card st
  change euclideanRank V C ≤ _
  omega

lemma pick_circuit (fs : F ⊆ pairs V) (he : e ∈ F)
    (nc : euclideanRank V (F.erase e) = euclideanRank V F) :
    ∃ C ⊆ F, e ∈ C ∧ (∀ f ∈ C, euclideanRank V (C.erase f) = euclideanRank V C) ∧
      ∃ v ∈ V, 4 ≤ (nbr (graphOf C) V v).card ∧ (nbr (graphOf C) V v).card ≤ 5 ∧
        rank (graphOf C) V ≤ rank (graphOf C) (V.erase v) + 4 := by
  obtain ⟨C,s,h,r,c⟩ := circuit_core fs he nc
  exact ⟨C,s,h,c,circuit_low (Subset.trans s fs) ⟨e,h⟩ r c⟩

end Rigidity.E3
