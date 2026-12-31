module

public import Rigidity.Euclidean3.LocalRigidity.CircuitCore

@[expose] public section

/-! Small orders, including the empty graph. Assign radial velocities at
a missing pair so that a displacement fixes every required distance. -/
noncomputable section
open Finset Matrix
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)}

theorem small_global (size : V.card ≤ 4) : GGR G V ↔ Clique G V := by
  refine ⟨?_,fun h => h.ggr⟩
  intro hg i hi j hj ne
  by_contra missed
  obtain ⟨p,hp,z,hz⟩ := small_radial (notMem_erase i V)
    (by rw [card_erase_of_mem hi]; omega) (fun k => if k = j then 2 else 1)
  have nz : z ⬝ᵥ z ≠ 0 := by
    intro zero
    have h := hz j (mem_erase.mpr ⟨ne.symm,hj⟩)
    simp [Four.dot_self_zero zero] at h
  let t := 2 / (z ⬝ᵥ z)
  have ht : t * (z ⬝ᵥ z) = 2 := div_mul_cancel₀ _ nz
  let q : Config n 3 := fun k => if k = i then p i + t • z else p k
  have change_at (k) (m : k ∈ V) (ki : k ≠ i) :
      sq (q k) (q i) - sq (p k) (p i) = t * (2 - 2 * (if k = j then 2 else 1)) := by
    rw [← hz k (mem_erase.mpr ⟨ki,m⟩)]
    conv_rhs => arg 2; lhs; rw [← ht]
    simp only [q,ki,if_false,if_true,sq,measure_sq,dotProduct,Pi.add_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  have fit (k) (m : k ∈ V) (a : G.Adj i k) : sq (q k) (q i) = sq (p k) (p i) := by
    have h := change_at k m a.ne.symm
    rw [if_neg (show k ≠ j by rintro rfl; exact missed a)] at h
    linarith
  have eq : Equivalent (restrict G V) 2 p q := by
    intro a b e
    by_cases h : a = i
    · subst a
      change sq (p i) (p b) = sq (q i) (q b)
      rw [sq_symm,sq_symm (q i)]
      exact (fit b e.2.1 e.2.2).symm
    by_cases k : b = i
    · subst b; exact (fit a e.1 e.2.2.symm).symm
    simp [q,h,k]
  have z' := change_at j hj ne.symm
  unfold sq at z'
  rw [← hg p hp q eq j hj i hi,if_pos rfl] at z'
  have t0 : t ≠ 0 := div_ne_zero (by norm_num) nz
  exact t0 (by linarith)

end Rigidity.E3
