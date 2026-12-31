module

public import Rigidity.Euclidean3.Elimination.StarParts

@[expose] public section

/-! Theorem 17. The dual rank of a star is its size less three and less
the number of freedoms left on deleting the vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {v : Fin n} {E : Pairs n}

lemma star_total (s : E ⊆ pairs V) : (∑ i ∈ V, (starAt E i).card) = 2 * E.card := by
  simp only [starAt,card_filter]
  rw [sum_comm]
  have count (e) (h : e ∈ E) :
      (∑ i ∈ V, if e.1 = i ∨ e.2 = i then 1 else 0) = 2 := by
    obtain ⟨p,lt⟩ := mem_filter.mp (s h)
    obtain ⟨a,b⟩ := mem_product.mp p
    rw [← card_filter]
    have eq : (V.filter fun i => e.1 = i ∨ e.2 = i) = {e.1,e.2} := by
      ext i
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · exact fun m => m.2.imp Eq.symm Eq.symm
      rintro (rfl|rfl) <;> simp [a,b]
    simp [eq,lt.ne]
  exact (sum_congr rfl count).trans (by simp [mul_comm])

lemma star_rank (size : 5 ≤ V.card) (hr : Rigid G V) (hv : v ∈ V) :
    dual V (edges G V) (starAt (edges G V) v) + 3 + freedom G V v =
      ((starAt (edges G V) v).card : ℤ) := by
  have ws := erase_subset v V
  have sz := card_erase_of_mem hv
  have s : edges G (V.erase v) ⊆ pairs (V.erase v) := filter_subset _ _
  have le := rank_inc s (pairs_mono ws)
  rw [rank_inside ws,clique_rank size ws (by omega)] at le
  rw [dual,star_complement,rank_inside ws,euclideanRank_edges,hr.2,freedom]
  omega

theorem freedomSum : Statement.freedomSum := by
  intro n G V hc hr
  have size : 5 ≤ V.card := hc.1
  have k := Parts.dual_bound hc hr
  have z : euclideanRank V ∅ = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using rank_bound (empty_subset (pairs V)))
  have d : dual V (edges G V) (edges G V) = ((edges G V).card : ℤ) - (3 * V.card - 6 : ℤ) := by
    rw [dual,sdiff_self,show (⊥ : Pairs n) = ∅ by rfl,z,euclideanRank_edges,hr.1.2]
    omega
  have a := sum_congr (Subset.antisymm (Subset.refl V) (Subset.refl V))
    (fun v m => star_rank size hr.1 m)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum,
    star_total (show edges G V ⊆ pairs V from filter_subset _ _)] at a
  rw [d] at k
  omega

end Rigidity.E3
