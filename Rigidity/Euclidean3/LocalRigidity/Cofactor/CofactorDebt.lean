module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.Cyclic
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMatroid

@[expose] public section

/-! Incidences at the five marked vertices after charging six
incidences to every other vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n k : ℕ} {G : Graph n} {V S : Finset (Fin n)}

lemma handshake (G : Graph n) (V : Finset (Fin n)) :
    (∑ i ∈ V, (nbr G V i).card) = 2 * (edges G V).card := by
  rw [← star_total (show edges G V ⊆ pairs V from filter_subset _ _)]
  exact sum_congr rfl fun _ m => (star_card m).symm

lemma marked_bound (sv : S ⊆ V) (sz : S.card = 5)
    (cnt : (edges G V).card + 6 + k = 3 * V.card)
    (high : ∀ i ∈ V \ S, 6 ≤ (nbr G V i).card) :
    (∑ i ∈ S, (nbr G V i).card) + 2 * k ≤ 18 := by
  have deg : (∑ _ ∈ V \ S, (6 : ℕ)) ≤ ∑ i ∈ V \ S, (nbr G V i).card :=
    sum_le_sum high
  rw [sum_const,smul_eq_mul] at deg
  have eq := sum_sdiff sv (f := fun i => (nbr G V i).card)
  rw [handshake] at eq
  have c := card_sdiff_add_card_eq_card sv
  omega

lemma cross_sum (sv : S ⊆ V) (G : Graph n) :
    (edges G V \ (edges G S ∪ edges G (V \ S))).card + 2 * (edges G S).card =
    ∑ i ∈ S, (nbr G V i).card := by
  let C := edges G V \ (edges G S ∪ edges G (V \ S))
  have e : (∑ i ∈ S, (nbr G V i).card) = ∑ i ∈ S, (starAt (edges G V) i).card :=
    sum_congr rfl fun _ m => (star_card (sv m)).symm
  rw [e]
  simp only [starAt,card_filter]
  rw [sum_comm]
  have count (p : Fin n × Fin n) (h : p ∈ edges G V) :
      (∑ i ∈ S, if p.1 = i ∨ p.2 = i then 1 else 0) =
      (if p ∈ C then 1 else 0) + (if p ∈ edges G S then 2 else 0) := by
    obtain ⟨a,g⟩ := mem_filter.mp h
    obtain ⟨m,l⟩ := mem_filter.mp a
    obtain ⟨x,y⟩ := mem_product.mp m
    have eq (i) : (if p.1 = i ∨ p.2 = i then 1 else 0 : ℕ) =
        (if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0) := by
      split_ifs <;> first | rfl | omega
    simp_rw [eq,sum_add_distrib,sum_ite_eq']
    by_cases b : p.1 ∈ S <;> by_cases c : p.2 ∈ S <;>
      simp [C,h,edges,pairs,mem_sdiff,x,y,b,c,l,g]
  rw [sum_congr rfl count,sum_add_distrib,← sum_filter,← sum_filter]
  have a : (edges G V).filter (· ∈ C) = C := filter_mem_eq_inter.trans
    (inter_eq_right.mpr sdiff_subset)
  have b : (edges G V).filter (· ∈ edges G S) = edges G S := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr (filter_subset_filter _ (pairs_mono sv))
  rw [a,b,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ 2]

lemma debt (sv : S ⊆ V) (sz : S.card = 5) (star : (edges G S).card = 4)
    (_k2 : 2 ≤ k) (_k4 : k ≤ 4) (cnt : (edges G V).card + 6 + k = 3 * V.card)
    (high : ∀ i ∈ V \ S, 6 ≤ (nbr G V i).card) :
    (edges G V \ (edges G S ∪ edges G (V \ S))).card + 2*k ≤ 10 := by
  have b := marked_bound sv sz cnt high
  rw [← cross_sum sv,star] at b
  omega

lemma debt_two (sv : S ⊆ V) (sz : S.card = 5) (_star : (edges G S).card = 4)
    (cnt : (edges G V).card + 6 + 2 = 3 * V.card)
    (high : ∀ i ∈ V \ S, 6 ≤ (nbr G V i).card)
    (low : ∀ i ∈ S, 3 ≤ (nbr G V i).card) : False := by
  have b := marked_bound sv sz cnt high
  have lower : (∑ _ ∈ S, (3 : ℕ)) ≤ ∑ i ∈ S, (nbr G V i).card := sum_le_sum low
  rw [sum_const,smul_eq_mul] at lower
  omega

end Rigidity.E3.Cofactor
