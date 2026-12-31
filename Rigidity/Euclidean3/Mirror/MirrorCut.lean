module

public import Rigidity.Euclidean3.Mirror.MirrorStress

@[expose] public section

/-! Section 8, final step. Once all velocities and their variations lie
in a common two-plane, an edge leaving the set of pinned vertices must
meet one of at most two exceptional points. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W D : Finset (Fin n)} {v a b : Fin n}
    {y r : Config n 4} {U : Submodule ℝ (Point 4)}

abbrev Form := Point 4 →ₗ[ℝ] ℝ

/-- The differential of the vertex and edge equations for a rank-one
symmetric perturbation. -/
structure Variation (G : Graph n) (V : Finset (Fin n))
    (y r : Config n 4) (U : Submodule ℝ (Point 4)) (L : Form) (d : Config n 4) : Prop where
  vertex : ∀ i, y i ⬝ᵥ d i + L (r i) * L (r i) = 0
  edge : ∀ i ∈ V, ∀ j ∈ V, G.Adj i j →
    sigma y d i j + 2 * L (r i) * L (r j) = 0
  zero : ∀ i ∈ V, r i = 0 → d i = 0
  plane : ∀ i ∈ V, r i ∈ U → d i ∈ U

lemma edge_boundary (dim : Module.finrank ℝ U ≤ 2) (m : Motion (restrict G V) y r)
    (inside : ∀ i ∈ V, r i ∈ U)
    (var : ∀ L, ∃ d, Variation G V y r U L d)
    {i j} (hi : i ∈ V) (hj : j ∈ V) (edge : G.Adj i j)
    (zi : r i = 0) (nj : r j ≠ 0) : ∀ z ∈ U, y i ⬝ᵥ z = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nj
  let L : Form := LinearMap.proj k
  have nz : L (r j) ≠ 0 := hk
  obtain ⟨d,h⟩ := var L
  have x := m.2 i j ⟨hi,hj,edge⟩
  have t := h.edge i hi j hj edge
  have e := h.zero i hi zi
  simp only [sigma,zi,e,dotProduct_zero,add_zero,map_zero,mul_zero,zero_mul] at x t
  let S := Submodule.span ℝ {r j}
  have sub : S ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr (inside j hj)
  have out : d j ∉ S := by
    intro mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have a := h.vertex j
    rw [← hc,dotProduct_smul,m.1 j,smul_zero,zero_add] at a
    exact mul_ne_zero nz nz a
  have sz : Module.finrank ℝ U ≤ Module.finrank ℝ S + 1 := by
    rw [show Module.finrank ℝ S = 1 from finrank_span_singleton nj]
    exact dim
  intro z hz
  obtain ⟨c,hc⟩ := codim_one S U sub sz (h.plane j hj (inside j hj)) out z hz
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hc
  rw [sub_eq_iff_eq_add.mp hb.symm,dotProduct_add,dotProduct_smul,dotProduct_smul,x,t,
    smul_zero,smul_zero,add_zero]

theorem contradiction (hc : Conn G V 4) (hv : v ∈ V)
    (hy : AlgebraicGeneric y) (m : Motion (restrict G (V.erase v)) y r)
    (ds : D ⊆ V.erase v) (size : 3 ≤ D.card) (pin : Pinned D r)
    (ha : a ∈ V.erase v) (hb : b ∈ V.erase v) (nz : y b ⬝ᵥ r a ≠ 0)
    (nz' : y a ⬝ᵥ r b ≠ 0) (dim : Module.finrank ℝ U ≤ 2)
    (inside : ∀ i ∈ V.erase v, r i ∈ U)
    (var : ∀ L, ∃ d, Variation G (V.erase v) y r U L d) : False := by
  let X := (V.erase v).filter fun i => ∀ z ∈ U, y i ⬝ᵥ z = 0
  have an : a ∉ X := fun h => nz' ((mem_filter.mp h).2 _ (inside b hb))
  have na : r a ≠ 0 := fun z => nz (by rw [z,dotProduct_zero])
  have small : X.card ≤ 2 := by
    by_contra! big
    apply na
    apply orthogonal_four hy (show 4 ≤ (insert a X).card by rw [card_insert_of_notMem an]; omega)
    intro i hi
    rcases mem_insert.mp hi with rfl|mi
    · exact m.1 _
    exact (mem_filter.mp mi).2 _ (inside a ha)
  obtain ⟨x,hx,xn⟩ := Finset.not_subset.mp (show ¬ D ⊆ X from fun sub => by
    have := card_le_card sub
    omega)
  let S := insert v X
  have sub : S ⊆ V := insert_subset hv ((filter_subset _ _).trans (erase_subset _ _))
  have sz : S.card < 4 := by have := card_insert_le v X; unfold S; omega
  have mem (i) : i ∈ V \ S ↔ i ∈ V.erase v ∧ i ∉ X := by
    simp only [S,mem_sdiff,mem_insert,mem_erase,not_or]
    tauto
  have xs := (mem x).mpr ⟨ds hx,xn⟩
  have hs := (mem a).mpr ⟨ha,an⟩
  have path := hc.2 S sub sz x xs a hs
  let Z := V.filter fun i => r i = 0
  have start : x ∈ Z := mem_filter.mpr ⟨(mem_sdiff.mp xs).1,pin x hx⟩
  apply na
  apply (mem_filter.mp (path.stays xs hs start ?_)).2
  intro i hi j hj edge zi
  refine mem_filter.mpr ⟨(mem_sdiff.mp hj).1,?_⟩
  by_contra nj
  obtain ⟨mi,ni⟩ := (mem i).mp hi
  exact ni (mem_filter.mpr ⟨mi,edge_boundary dim m inside var mi ((mem j).mp hj).1
    edge (mem_filter.mp zi).2 nj⟩)

end Rigidity.E3.Mirror
