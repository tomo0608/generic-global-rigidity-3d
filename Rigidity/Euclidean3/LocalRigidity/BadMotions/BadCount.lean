module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadInside

@[expose] public section

/-! JT Proposition 5.10. Charging external vertices of degree five
isolates a short list of local obstructions. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}

theorem degree_limit (sub : S ⊆ V) (sz : S.card = 5)
    (count : (edges G V).card + 7 = 3 * V.card)
    (degree : ∀ i ∈ V, i ∉ S → 5 ≤ (nbr G V i).card)
    (a : ∀ i ∈ V, Five G V S i → ∀ j ∈ nbr G V i, ¬ Five G V S j)
    (b : ∀ i ∈ V, Five G V S i →
      ((nbr G V i).filter fun j => j ∉ S ∧ (nbr G V j).card = 6).card ≤ 1)
    (c : ∀ i ∈ V, i ∉ S → (nbr G V i).card = 7 →
      ((nbr G V i).filter (Five G V S)).card ≤ 4) :
    3 * (∑ i ∈ S, (nbr G V i).card) + 2 * (edges G S).card ≤ 64 := by
  have localBound (i) (hi : i ∈ V) :
      24 + (∑ j ∈ V, pay G V S i j) +
        (if i ∈ S then 3 * (nbr G V i).card + (nbr G S i).card else 0) ≤
        4 * (nbr G V i).card + (if i ∈ S then 24 else 0) + (∑ j ∈ V, pay G V S j i) := by
    have out : (∑ j ∈ V, pay G V S i j) =
        ((nbr G V i).filter fun j => Pays G V S i ∧ Five G V S j).card := by
      simp only [pay,nbr,filter_filter,card_filter]
    rw [out]
    have cap := card_filter_le (nbr G V i) (fun j => Pays G V S i ∧ Five G V S j)
    by_cases ins : i ∈ S
    · simp only [if_pos ins]
      let P := fun j => Pays G V S i ∧ Five G V S j
      have l : nbr G S i ⊆ (nbr G V i).filter (fun j => ¬ P j) := by
        intro j hj
        obtain ⟨s,g⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub s,g⟩,fun h => h.2.1 s⟩
      have lim := card_le_card l
      have plus := card_filter_add_card_filter_not (s := nbr G V i) P
      unfold P at plus lim
      omega
    have d := degree i hi ins
    simp only [if_neg ins,add_zero]
    by_cases seven : (nbr G V i).card = 7
    · have ca := c i hi ins seven
      have t : Pays G V S i := .inr seven.ge
      have e : (nbr G V i).filter (fun j => Pays G V S i ∧ Five G V S j) = (nbr G V i).filter (Five G V S) := by ext j; simp [t]
      rw [e]
      omega
    by_cases high : 8 ≤ (nbr G V i).card
    · omega
    have t : ¬ Pays G V S i := fun h => by have := h.resolve_left ins; omega
    simp [t]
    by_cases five : (nbr G V i).card = 5
    · have f : Five G V S i := ⟨ins,five⟩
      have income : (∑ j ∈ V, pay G V S j i) = ((nbr G V i).filter (Pays G V S)).card := by
        simp only [pay,nbr,filter_filter,card_filter,f,and_true]
        exact sum_congr rfl fun j _ => by rw [G.adj_comm]
      have lim : ((nbr G V i).filter fun j => ¬ Pays G V S j).card ≤ 1 := by
        apply le_trans _ (b i hi f)
        apply card_le_card
        intro j hj
        obtain ⟨mem,bad⟩ := mem_filter.mp hj
        have y := a i hi f j mem
        unfold Pays at bad
        unfold Five at y
        simp only [not_or] at bad
        have ne : (nbr G V j).card ≠ 5 := fun h => y ⟨bad.1,h⟩
        have x := degree j (mem_filter.mp mem).1 bad.1
        have lt := bad.2
        exact mem_filter.mpr ⟨mem,bad.1,by omega⟩
      have z := card_filter_add_card_filter_not (s := nbr G V i) (Pays G V S)
      rw [income]; omega
    omega
  have sum := sum_le_sum localBound
  have handshake : (∑ i ∈ V, (nbr G V i).card) = 2 * (edges G V).card := by
    rw [← star_total (show edges G V ⊆ pairs V from filter_subset _ _)]
    exact sum_congr rfl fun i hi => (star_card hi).symm
  have ss : V.filter (· ∈ S) = S := by ext i; simp; exact fun hi => sub hi
  simp only [sum_add_distrib,← mul_sum,handshake,← sum_filter,ss,sum_const,sz,smul_eq_mul] at sum
  have hand : (∑ i ∈ S, (nbr G S i).card) = 2 * (edges G S).card := by
    rw [← star_total (show edges G S ⊆ pairs S from filter_subset _ _)]
    exact sum_congr rfl fun i hi => (star_card hi).symm
  rw [sum_comm (f := fun i j => pay G V S j i)] at sum
  omega


lemma Minimal.affine_small (c : Minimal G V S p) (small : (edges G S).card ≤ 2) :
    BadA (motions G V p) S p := by
  rcases c.bad with h|⟨a,ha,b,hb,ab,fix,_⟩
  · exact h
  let D := S \ {a,b}
  have dc : D.card = 3 := triple c.size ha hb ab
  have sub : D ⊆ S := sdiff_subset
  have cl : pairs D ⊆ edges G S := by
    intro e he
    obtain ⟨m,ne⟩ := mem_filter.mp he
    obtain ⟨l,r⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub l,sub r⟩,ne⟩,
      c.saturated _ (sub l) _ (sub r) ne.ne (fix _ l _ r ne.ne)⟩
  have z := pairs_twice D
  rw [dc] at z
  have k := card_le_card cl
  omega

lemma Minimal.count_contra (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (lim : 3 * (∑ i ∈ S, (nbr G V i).card) + 2 * (edges G S).card ≤ 64) : False := by
  have base : 20 ≤ ∑ i ∈ S, (nbr G V i).card := by
    simpa only [sum_const,c.size,smul_eq_mul] using sum_le_sum (fun i hi => c.inside hp hi)
  have small : (edges G S).card ≤ 2 := by omega
  obtain ⟨aff,v,hv,w,hw,ne,f⟩ := c.affine_small small
  have adj := c.saturated _ hv _ hw ne f
  have pos := card_pos.mpr (show (edges G S).Nonempty from ⟨_,pair_edge hv hw adj⟩)
  have d : (nbr G V v).card ≤ 4 := by
    by_contra! big
    have less : (∑ _ ∈ S, 4) < ∑ i ∈ S, (nbr G V i).card :=
      sum_lt_sum (fun i hi => c.inside hp hi) ⟨v,hv,big⟩
    rw [sum_const,c.size,smul_eq_mul] at less
    omega
  have hand : (∑ i ∈ S, (nbr G S i).card) = 2 * (edges G S).card := by
    rw [← star_total (show edges G S ⊆ pairs S from filter_subset _ _)]
    exact sum_congr rfl fun i hi => (star_card hi).symm
  obtain ⟨i,hi,iso⟩ : ∃ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j := by
    by_contra! many
    have low : (∑ _ ∈ S, 1) ≤ ∑ i ∈ S, (nbr G S i).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,h⟩ := many i hi
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
    rw [sum_const,c.size,smul_eq_mul,hand] at low
    omega
  have iv : i ≠ v := fun e => iso w hw (e.symm ▸ adj)
  have iw : i ≠ w := fun e => iso v hv (e.symm ▸ adj.symm)
  have cap : (nbr G S v).card ≤ 2 := by
    rw [← star_card hv]
    exact (card_filter_le _ _).trans small
  obtain ⟨j,hj,jv,ji,miss⟩ : ∃ j ∈ S, j ≠ v ∧ j ≠ i ∧ ¬ G.Adj v j := by
    by_contra! all
    have sub : S ⊆ insert v (insert i (nbr G S v)) := by
      intro j hj
      by_cases jv : j = v
      · simp [jv]
      by_cases ji : j = i
      · simp [ji]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hj,all _ hj jv ji⟩))
    have k := card_le_card sub
    rw [c.size] at k
    have l := card_insert_le v (insert i (nbr G S v))
    have r := card_insert_le i (nbr G S v)
    omega
  obtain ⟨q,m,nt⟩ := aff.2
  have ei := mem_erase.mpr ⟨iv,hi⟩
  have ej := mem_erase.mpr ⟨jv,hj⟩
  have test := c.ext_test hp aff hv d ei (iso v hv)
  apply c.active hp m nt hi hw iw (iso w hw)
  exact fixed_inside hp c aff hv test ei ej (mem_filter.mpr ⟨c.sub hw,adj⟩) m
    (c.active hp m nt hv hj jv.symm miss) (c.active hp m nt hi hj ji.symm (iso _ hj))

end Rigidity.E3.Bad
