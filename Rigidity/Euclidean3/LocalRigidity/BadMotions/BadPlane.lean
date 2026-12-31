module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadMixed

@[expose] public section

/-! Simultaneous vanishing at two external labels forces a trivial
motion. A quadric vanishing on a hyperplane and four generic points
off that hyperplane is zero. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {F : Form n} {p : Config n 4}

namespace Cluster
variable {G : Graph n} {S V U : Finset (Fin n)} {q : Config n 4}
  {i j w a b : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}
variable (c : Cluster F G V S U p w L)
include c

lemma two_positions (hi : i ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (ne : a ≠ b) (m : q ∈ kernelSpace F G V S U p w L i)
    (z : atLabel G V U p w L i a q = 0) (y : atLabel G V U p w L i b q = 0) :
    q ∈ cliqueSpace ((V \ U).erase w) p := by
  have readyQ := (show q ∈ ready F G V S U p w L i by rw [← c.kernel_ready hi]; exact m)
  apply c.skew_kernel hi readyQ
  intro j hj
  let Y := (nbr G V j).erase w
  let T := insert w ({a,b} : Finset (Fin n))
  have wa := (c.stars a ha).ne
  have wb := (c.stars b hb).ne
  have tn : T.card = 3 := by simp [T,wa,wb,ne]
  have ds : Disjoint T Y := by
    apply disjoint_left.mpr
    intro k hk g
    obtain ⟨d,t⟩ := mem_erase.mp g
    have u : k ∈ U := (insert_subset ha (singleton_subset_iff.mpr hb))
      ((mem_insert.mp hk).resolve_left d)
    exact disjoint_left.mp (c.noutside hj) t u
  have vanish (k) (hk : k ∈ T) : atLabel G V U p w L i k q = 0 := by
    simp only [T,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact m.2
    · exact z
    exact y
  apply skew_plane (c.stars i hi).hp tn (c.stars j hj).four ds
  · have aux (k) (hk : k ∈ T) (l) (hl : l ∈ T) (kw : k ≠ w) :
        p k ⬝ᵥ polar (L j q) (p l) = 0 := by
      rw [polar_eval]
      exact c.zeros_pair hi hj kw m (vanish k hk) (vanish l hl)
    intro k hk l hl
    by_cases e : k = w
    · by_cases f : l = w
      · rw [e,f,polar_eval,show p w ⬝ᵥ L j q *ᵥ p w = 0 from zero_quad readyQ hj,add_zero]
      rw [polar_sym]; exact aux _ hl _ hk f
    exact aux _ hk _ hl e
  intro k hk
  rw [quadratic,← (c.stars j hj).fit q k hk]
  exact (show Motion (restrict G ((V \ U).erase w)) p q from m.1.1).1 k

end Cluster
end Rigidity.E3.Bad
