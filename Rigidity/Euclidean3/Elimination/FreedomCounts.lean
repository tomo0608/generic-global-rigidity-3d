module

public import Rigidity.Euclidean3.Elimination.Freedom

@[expose] public section

/-! The grouped inequality following Theorem 17. The sum is taken over
the realized freedoms at least three. All other multiplicities vanish. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)}

/-- The multiplicity `n_j` of the deletion freedom `j`. -/
def freedomCount (G : Graph n) (V : Finset (Fin n)) (j : ℕ) : ℕ :=
  (V.filter fun v => freedom G V v = j).card

lemma freedomCount_eq_zero (j : ℕ) (out : j ∉ V.image (freedom G V)) :
    freedomCount G V j = 0 := by
  apply card_eq_zero.mpr
  ext v
  simp only [mem_filter]
  constructor
  · exact fun m => (out (mem_image.mpr ⟨v,m.1,m.2⟩)).elim
  simp

lemma freedom_excess :
    (∑ j ∈ (V.image (freedom G V)).filter (3 ≤ ·), (j-2) * freedomCount G V j) =
      ∑ v ∈ V, (freedom G V v - 2) := by
  simp only [freedomCount,card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  by_cases h : 3 ≤ freedom G V v
  · simp [h,mem_image_of_mem _ hv]
  simp [h,show freedom G V v - 2 = 0 by omega]

/-- Theorem 17, grouped by the number of freedoms after a vertex deletion. -/
theorem freedomCounts (hc : Conn G V 4) (hr : RR G V) :
    10 + (∑ j ∈ (V.image (freedom G V)).filter (3 ≤ ·), (j-2) * freedomCount G V j)
      ≤ 2 * freedomCount G V 0 + freedomCount G V 1 := by
  have local_count (j : ℕ) :
      j + (2 * (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0)) =
        2 + (j - 2) := by split_ifs <;> omega
  have count := sum_congr (Subset.antisymm (Subset.refl V) (Subset.refl V))
    (fun v _ => local_count (freedom G V v))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,
    ← card_filter,sum_const,smul_eq_mul] at count
  rw [freedom_excess,freedomCount,freedomCount]
  have h := freedomSum G V hc hr
  omega

end Rigidity.E3
