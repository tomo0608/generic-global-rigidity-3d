module

public import Rigidity.Euclidean3.FivePoints.FiveProofBasis
public import Rigidity.Euclidean3.Elimination.Freedom

@[expose] public section

/-! The degree-sum argument. Each external degree-five vertex receives
one unit from each neighbour in S or of degree at least seven. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V : Finset (Fin n)} {p : Config n 4}

structure Minimal (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4)
    : Prop extends Counter G V S p where
  ind : rank G V = (edges G V).card
  count : (edges G V).card + 7 = 3 * V.card
  minimal : ∀ W : Finset (Fin n), W.card < V.card → ∀ H, ¬ Counter H W S p

lemma minimal_exists (jt : Source.jt44) (hp : AlgebraicGeneric p) (c : Counter G V S p) :
    ∃ H W, Minimal H W S p := by
  let T := (univ : Finset (Finset (Fin n))).filter fun W => ∃ H, Counter H W S p
  obtain ⟨W,h,small⟩ := exists_min_image T card
    ⟨V,mem_filter.mpr ⟨mem_univ _,G,c⟩⟩
  obtain ⟨J,d⟩ := (mem_filter.mp h).2
  obtain ⟨H,k,u,a⟩ := d.basis jt hp
  exact ⟨H,W,k,u,a,fun X less L e =>
    (not_lt_of_ge (small X (mem_filter.mpr ⟨mem_univ _,L,e⟩))) less⟩

def Five (G : Graph n) (V S : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∉ S ∧ (nbr G V i).card = 5

def Pays (G : Graph n) (V S : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ S ∨ 7 ≤ (nbr G V i).card

def pay (G : Graph n) (V S : Finset (Fin n)) (i j : Fin n) : ℕ :=
  if G.Adj i j ∧ Pays G V S i ∧ Five G V S j then 1 else 0

theorem degree_obstruction (sub : S ⊆ V) (sz : S.card = 5)
    (count : (edges G V).card + 7 = 3 * V.card)
    (degree : ∀ i ∈ V, 5 ≤ (nbr G V i).card)
    (a : ∀ i ∈ V, Five G V S i → ∀ j ∈ nbr G V i, ¬ Five G V S j)
    (b : ∀ i ∈ V, Five G V S i →
      ((nbr G V i).filter fun j => j ∉ S ∧ (nbr G V j).card = 6).card ≤ 1)
    (c : ∀ i ∈ V, i ∉ S → (nbr G V i).card = 7 →
      ((nbr G V i).filter (Five G V S)).card ≤ 4) : False := by
  have localBound (i) (hi : i ∈ V) :
      24 + (∑ j ∈ V, pay G V S i j) ≤
        4 * (nbr G V i).card + (if i ∈ S then 9 else 0) + (∑ j ∈ V, pay G V S j i) := by
    have out : (∑ j ∈ V, pay G V S i j) =
        ((nbr G V i).filter fun j => Pays G V S i ∧ Five G V S j).card := by
      simp only [pay,nbr,filter_filter,card_filter]
    rw [out]
    have cap := card_filter_le (nbr G V i) (fun j => Pays G V S i ∧ Five G V S j)
    have d := degree i hi
    by_cases ins : i ∈ S
    · rw [if_pos ins]; omega
    rw [if_neg ins]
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
        have x := degree j (mem_filter.mp mem).1
        have y := a i hi f j mem
        unfold Pays at bad
        unfold Five at y
        simp only [not_or] at bad
        have ne : (nbr G V j).card ≠ 5 := fun h => y ⟨bad.1,h⟩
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
  rw [sum_comm (f := fun i j => pay G V S j i)] at sum
  omega

end Rigidity.E3.FiveProof
