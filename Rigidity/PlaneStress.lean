import Rigidity.PlaneSamples
open Function SimpleGraph
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

abbrev StressForm (G : Graph n) := (Edge G → ℝ) →ₗ[ℝ] ℝ

def Equilibrium (p : ℝ) (x : Config n 2) (L : StressForm G) :=
  ∀ u, L (rowMap G p x u) = 0

lemma split_row (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (hc : ForestCircuit G 2) (e : Edge G) (r : Edge G → ℝ) :
    ∃ u, ∃ t : ℝ, r = rowMap G p x u + t • (Pi.single e 1 : Edge G → ℝ) := by
  let D := G.deleteEdges {s(src e,dst e)}
  have le : D ≤ G := deleteEdges_le _
  have lt : D < G := by
    refine lt_of_le_of_ne le ?_
    intro eq
    have h : ec D + 1 = ec G := delete_count e
    rw [eq] at h
    omega
  obtain ⟨u,hu⟩ := fullRows_iff_surjective.mp (universal hp hne hx D (hc.2 D lt))
    (fun i => r (incl le i))
  refine ⟨u,r e - rowMap G p x u e,?_⟩
  funext i
  by_cases he : i = e
  · subst i; simp
  let j : Edge D := ⟨i.val,i.property.1,deleteEdges_adj.mpr ⟨i.property.2,
    fun bad => he (edge_inj bad)⟩⟩
  have eq : rowMap G p x u i = r i := congrFun hu j
  simp [Pi.single_apply,he,eq]

lemma stress_nonzero (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (hc : ForestCircuit G 2) {L : StressForm G} (h : Equilibrium p x L) (ne : L ≠ 0)
    (e : Edge G) : L (Pi.single e 1) ≠ 0 := by
  intro hz
  apply ne
  apply LinearMap.ext
  intro r
  obtain ⟨u,t,rfl⟩ := split_row hp hne hx hc e r
  rw [map_add,h,map_smul,hz,smul_zero,zero_add]
  rfl

theorem normalized_stress (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (hc : ForestCircuit G 2) (e : Edge G) :
    ∃! L : StressForm G, Equilibrium p x L ∧ L (Pi.single e 1) = 1 := by
  have lt : LinearMap.range (rowMap G p x) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    exact hc.1 (necessary_forests (g := weights G p x)
      (fullRows_iff_surjective.mpr (LinearMap.range_eq_top.mp eq)))
  obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have eq : Equilibrium p x L := fun u => hL ⟨u,rfl⟩
  have nz := stress_nonzero hp hne hx hc eq ne e
  let F := (L (Pi.single e 1))⁻¹ • L
  have hf : Equilibrium p x F := by intro u; simp [F,eq u]
  have one : F (Pi.single e 1) = 1 := by simp [F,nz]
  refine ⟨F,⟨hf,one⟩,?_⟩
  rintro K ⟨hk,h1⟩
  apply LinearMap.ext
  intro r
  obtain ⟨u,t,rfl⟩ := split_row hp hne hx hc e r
  rw [map_add,map_add,hk u,hf u,map_smul,map_smul,h1,one]

theorem stress_line (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (hc : ForestCircuit G 2) (e : Edge G) :
    ∃ L : StressForm G, (∀ i, L (Pi.single i 1) ≠ 0) ∧
      (∀ K : StressForm G, Equilibrium p x K ↔ K = K (Pi.single e 1) • L) ∧
      LinearMap.range (rowMap G p x) = LinearMap.ker L := by
  obtain ⟨L,⟨hL,he⟩,_⟩ := normalized_stress hp hne hx hc e
  have ne : L ≠ 0 := by intro h; simp [h] at he
  refine ⟨L,stress_nonzero hp hne hx hc hL ne,?_,?_⟩
  · intro K
    constructor
    · intro hK
      apply LinearMap.ext
      intro r
      obtain ⟨u,t,rfl⟩ := split_row hp hne hx hc e r
      simp [hK u,hL u,he,mul_comm]
    · intro h u
      exact (LinearMap.congr_fun h _).trans (by simp [hL u])
  · apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      exact hL u
    intro r hr
    obtain ⟨u,t,rfl⟩ := split_row hp hne hx hc e r
    rw [LinearMap.mem_ker,map_add,hL u,map_smul,he,zero_add,smul_eq_mul,mul_one] at hr
    exact ⟨u,by rw [hr,zero_smul,add_zero]⟩
end Rigidity.Plane
