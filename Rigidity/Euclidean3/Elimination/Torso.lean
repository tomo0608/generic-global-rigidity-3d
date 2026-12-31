module

public import Rigidity.Euclidean3.Geometry.Basic

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V B C X Y : Finset (Fin n)} {i j k v : Fin n}

theorem via_empty (h : Via G ∅ i j) : i = j ∨ G.Adj i j := by
  cases h with
  | refl => exact .inl rfl
  | edge e => exact .inr e
  | join hx => simp at hx

theorem via_single (h : Via G {v} i j) :
    i = j ∨ G.Adj i j ∨ (G.Adj i v ∧ G.Adj v j) := by
  induction h with
  | refl => exact .inl rfl
  | edge e => exact .inr (.inl e)
  | @join a b c hc _ _ left right =>
    obtain rfl := mem_singleton.mp hc
    rcases left with rfl | e | ⟨_, e⟩
    · exact right
    · rcases right with rfl | f | ⟨f, _⟩
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨e,f⟩)
      · exact (f.ne rfl).elim
    · exact (e.ne rfl).elim

@[simp] lemma torso_self (G : Graph n) (V : Finset (Fin n)) : torso G V V = G := by
  unfold torso
  rw [sdiff_self]
  apply SimpleGraph.ext
  funext i j
  exact propext ⟨fun h => (via_empty h.2).resolve_left h.1, fun h => ⟨h.ne, .edge h⟩⟩

lemma torso_erase (hv : v ∈ V) : torso G V (V.erase v) = fill G {v} := by
  unfold torso
  congr 1
  ext i
  simp only [mem_sdiff, mem_erase, mem_singleton]
  by_cases e : i = v <;> simp [e, hv]

lemma Via.lift (h : Via G X i j) (Y : Finset (Fin n)) : Via (fill G X) Y i j := by
  by_cases e : i = j
  · exact e ▸ Via.refl _
  exact .edge ⟨e,h⟩

lemma Via.spliceLeft (hk : k ∈ X) (a : Via G X i k) (b : Via (fill G X) Y k j) :
    Via (fill G X) Y i j := by
  induction b with
  | refl => exact a.lift _
  | edge e => exact (Via.join hk a e.2).lift _
  | join hy _ right l _ => exact .join hy (l hk a) right

lemma Via.splice (hk : k ∈ X) (a : Via (fill G X) Y i k) (b : Via (fill G X) Y k j) :
    Via (fill G X) Y i j := by
  induction a with
  | refl => exact b
  | edge e => exact .spliceLeft hk e.2 b
  | join hy left _ _ r => exact .join hy left (r hk b)

lemma via_union : Via G (X ∪ Y) i j ↔ Via (fill G X) Y i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | edge e => exact .edge ⟨e.ne, .edge e⟩
    | join hk _ _ a b =>
      rcases mem_union.mp hk with hx | hy
      · exact .splice hx a b
      · exact .join hy a b
  · intro h
    induction h with
    | refl => exact .refl _
    | edge e => exact e.2.mono subset_union_left
    | join hk _ _ a b => exact .join (mem_union_right _ hk) a b

theorem torso_torso (h : C ⊆ B) (s : B ⊆ V) :
    torso (torso G V B) B C = torso G V C := by
  have sets : V \ C = V \ B ∪ (B \ C) := by
    ext x
    simp only [mem_union, mem_sdiff]
    have hc := @h x
    have hb := @s x
    tauto
  unfold torso
  rw [sets]
  apply SimpleGraph.ext
  funext i j
  exact propext (and_congr_right' via_union.symm)

theorem Conn.torso (hc : Conn G V 4) (s : B ⊆ V) (hB : 5 ≤ B.card) :
    Conn (E3.torso G V B) B 4 := by
  refine ⟨hB, ?_⟩
  intro S ss hs i hi j hj
  have sub : B \ S ⊆ V \ S := sdiff_subset_sdiff s (Subset.refl _)
  have path := hc.2 S (Subset.trans ss s) hs _ (sub hi) _ (sub hj)
  apply via_union.mp
  apply path.mono
  intro u hu
  have h := mem_sdiff.mp hu
  by_cases hb : u ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,h.2⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨h.1,hb⟩)


lemma Via.first (h : Via G X i j) (ne : i ≠ j) : G.Adj i j ∨ ∃ k ∈ X, G.Adj i k := by
  induction h with
  | refl i => exact (ne rfl).elim
  | edge e => exact .inl e
  | @join a b c hc _ _ left right =>
    by_cases e : a = c
    · subst c
      exact right ne
    rcases left e with adj | hit
    · exact .inr ⟨_, hc, adj⟩
    exact .inr hit

lemma nbr_subset : nbr G V v ⊆ V.erase v := by
  intro u hu
  obtain ⟨hv, adj⟩ := mem_filter.mp hu
  exact mem_erase.mpr ⟨adj.ne.symm, hv⟩

theorem Conn.degree {d : ℕ} (hc : Conn G V d) (hv : v ∈ V) : d ≤ (nbr G V v).card := by
  by_contra! bad
  have sub : nbr G V v ⊆ V := filter_subset _ _
  have left := card_sdiff_add_card_eq_card sub
  have hvt : v ∈ V \ nbr G V v := mem_sdiff.mpr ⟨hv, fun h => (mem_filter.mp h).2.ne rfl⟩
  have order := hc.1
  obtain ⟨w, hw, ne⟩ := exists_mem_ne
    (s := V \ nbr G V v) (by omega) v
  have no (u) (hu : u ∈ V \ nbr G V v) (h : G.Adj v u) : False :=
    (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩)
  rcases (hc.2 _ sub bad v hvt w hw).first ne.symm with e | ⟨u,hu,e⟩
  · exact no w hw e
  exact no u hu e

theorem Conn.five_clique (hc : Conn G V 4) (hn : V.card = 5) : Clique G V := by
  intro a ha b hb ne
  have eq : nbr G V a = V.erase a := eq_of_subset_of_card_le nbr_subset (by
    rw [card_erase_of_mem ha,hn]
    exact hc.degree ha)
  have h : b ∈ nbr G V a := eq.symm ▸ mem_erase.mpr ⟨ne.symm,hb⟩
  exact (mem_filter.mp h).2

theorem Clique.not_k55 (cl : Clique G B) (sub : B ⊆ V) (size : 3 ≤ B.card) : ¬ K55 G V := by
  rintro ⟨_,L,⟨_,hl⟩,_⟩
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have ns : ¬ B ⊆ {a,b} := by
    intro s
    have t := (card_le_card s).trans card_le_two
    omega
  obtain ⟨c,hc,nc⟩ := Finset.not_subset.mp ns
  simp only [mem_insert, mem_singleton, not_or] at nc
  have ab := (hl _ (sub ha) _ (sub hb)).mp (cl _ ha _ hb ne)
  have ca := (hl _ (sub hc) _ (sub ha)).mp (cl _ hc _ ha nc.1)
  have cb := (hl _ (sub hc) _ (sub hb)).mp (cl _ hc _ hb nc.2)
  tauto

theorem Conn.fill_not_k55 (hc : Conn G V 4) (hv : v ∈ V) :
    ¬ K55 (fill G {v}) (V.erase v) := by
  have cl : Clique (fill G {v}) (nbr G V v) := by
    intro i hi j hj ne
    exact ⟨ne, .join (mem_singleton_self v) (.edge (mem_filter.mp hi).2.symm)
      (.edge (mem_filter.mp hj).2)⟩
  exact cl.not_k55 nbr_subset (le_trans (by decide : 3 ≤ 4) (hc.degree hv))

end Rigidity.E3
