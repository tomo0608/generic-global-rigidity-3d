import Rigidity.PlaneCompare
open SimpleGraph Function
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

def Saturated (G : Graph n) (p : ℝ) (x : Config n 2) :=
  ∀ u, rowMap G p x u = 0 → ∀ e : Edge G, u (src e) = u (dst e)

theorem circuit_saturated (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (hc : ForestCircuit G 2) : Saturated G p x := by
  have h (e : Edge G) : rowRank G p x ≤ rowRank (G.deleteEdges {s(src e,dst e)}) p x := by
    let D := G.deleteEdges {s(src e,dst e)}
    have ct : ec D + 1 = ec G := delete_count e
    have lt : D < G := by
      refine lt_of_le_of_ne (deleteEdges_le _) ?_
      intro eq
      rw [eq] at ct
      omega
    have h := circuit_rank hp hne hx hc e
    change _ ≤ rowRank D p x
    rw [rank_independent (universal hp hne hx D (hc.2 D lt))]
    exact (Nat.add_right_cancel (h.trans ct.symm)).le
  exact fun u hu => saturated (universal hp hne hx) h u (congrFun hu)

theorem Saturated.rank (h : Saturated G p x) : rowRank G p x = (n - cc G)*2 :=
  le_antisymm (component_bound G p x) (component_lower (fun u hu => h u (funext hu)))

lemma axis_independent (hp : 1 < p) (h : Saturated G p x) (e : Edge G)
    (nz : ∀ k, delta (axis x k) e ≠ 0) :
    LinearIndependent ℝ (fun k => coord G p k x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let u : Config n 2 := fun i k => c k * x i k
  have he : rowMap G p x u = 0 := by
    rw [rate_plane hp c (by intro k f; simp [axis,delta,u,mul_sub])]
    simpa only [Fin.sum_univ_two] using hc
  intro k
  have eq : c k * delta (axis x k) e = 0 := by
    rw [delta,axis,axis,mul_sub]
    exact sub_eq_zero.mpr (congrFun (h u he e) k)
  exact (mul_eq_zero.mp eq).resolve_right (nz k)

lemma axis_minor (hp : 1 < p) (h : Saturated G p x) (e : Edge G)
    (nz : ∀ k, delta (axis x k) e ≠ 0) :
    ∃ i j, coord G p 0 x i * coord G p 1 x j - coord G p 1 x i * coord G p 0 x j ≠ 0 := by
  obtain ⟨z,hz⟩ := Star.sample_basis (axis_independent hp h e nz)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => coord G p j x (z i)
  have ne : M.det ≠ 0 := isUnit_iff_ne_zero.mp
    (M.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp hz))
  rw [Matrix.det_fin_two] at ne
  exact ⟨z 0,z 1,ne⟩
end Rigidity.Plane
