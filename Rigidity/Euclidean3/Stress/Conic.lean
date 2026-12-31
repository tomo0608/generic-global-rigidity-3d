module

public import Rigidity.Euclidean3.Stress.PositiveOpen
public import Rigidity.Euclidean3.Elimination.StarSpace

@[expose] public section

/-! On the full-span locus, attaining the clique rank rules out
a conic at infinity. The rank persists near a generic realization. -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 3}

lemma rank_near (hp : AlgebraicGeneric p) (G : Graph n) :
    ∀ᶠ q in 𝓝 p, rowRank G 2 q = rowRank G 2 p := by
  obtain ⟨H,sub,s,i⟩ := basis_rows G 2 p
  filter_upwards [independent_near (by norm_num : (1 : ℝ) < 2) (Four.strict_generic hp) i]
    with q h
  exact le_antisymm (at_generic hp q G) (((rank_mono_spans s).trans
    ((rank_independent i).trans (rank_independent h).symm).le).trans (rank_mono sub))

lemma FullSpan.no_quadric (span : FullSpan V p) (ne : V.Nonempty)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (sym : Q.IsSymm)
    (z : ∀ i ∈ V, ∀ j ∈ V, (p i - p j) ⬝ᵥ Q *ᵥ (p i - p j) = 0) : Q = 0 := by
  obtain ⟨o,ho⟩ := ne
  have zero (i) (hi : i ∈ V) : Q *ᵥ (p i - p o) = 0 := by
    apply span _ (p o ⬝ᵥ Q *ᵥ (p i - p o))
    intro j hj
    let x := p i - p o
    let y := p j - p o
    have xy : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
      rw [dotProduct_mulVec,← mulVec_transpose,sym.eq,dotProduct_comm]
    have h := z i hi j hj
    rw [show p i - p j = x - y by unfold x y; abel,mulVec_sub,sub_dotProduct,
      dotProduct_sub,dotProduct_sub,xy] at h
    have a : x ⬝ᵥ Q *ᵥ x = 0 := z i hi o ho
    have b : y ⬝ᵥ Q *ᵥ y = 0 := z j hj o ho
    apply sub_eq_zero.mp
    rw [← sub_dotProduct]
    change y ⬝ᵥ Q *ᵥ x = 0
    linarith
  ext k l
  have h : Q k = 0 := by
    apply span _ (p o ⬝ᵥ Q k)
    intro j hj
    apply sub_eq_zero.mp
    rw [← sub_dotProduct,dotProduct_comm]
    exact congrFun (zero j hj) k
  exact congrFun h l

theorem no_conic_of_rank (span : FullSpan V p) (size : 5 ≤ V.card)
    (r : rowRank (restrict G V) 2 p = 3 * V.card - 6) : NoConic G V p := by
  let H := restrict (graphOf (pairs V)) V
  have sub : restrict G V ≤ H := by
    intro i j a
    have k := a.2.2.ne
    refine ⟨a.1,a.2.1,(SimpleGraph.fromRel_adj _ _ _).mpr ⟨k,?_⟩⟩
    rcases lt_or_gt_of_ne k with l|l
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨a.1,a.2.1⟩,l⟩)
    exact .inr (mem_filter.mpr ⟨mem_product.mpr ⟨a.2.1,a.1⟩,l⟩)
  obtain ⟨q,hq⟩ := generic_exists n
  have b : rowRank H 2 p ≤ rowRank (restrict G V) 2 p := by
    rw [r,← clique_rank size (Subset.refl V) (by omega),euclideanRank,rank_at_generic hq]
    exact at_generic hq p H
  intro Q sym z
  let u : Config n 3 := fun i => Q *ᵥ p i
  have eq (i j) : vel p u i j = (p i - p j) ⬝ᵥ Q *ᵥ (p i - p j) := by
    rw [mulVec_sub]; rfl
  have k : u ∈ LinearMap.ker (rowMap (restrict G V) 2 p) :=
    mem_row_ker.mpr fun i hi j hj a => (eq _ _).trans (z i hi j hj a)
  have h : u ∈ flex V p (pairs V) := LinearMap.mem_ker.mpr
    (funext (spans_of_rank sub b u (congrFun (LinearMap.mem_ker.mp k))))
  apply span.no_quadric (card_pos.mp (by omega)) sym
  exact fun _ i _ j => (eq _ _).symm.trans (clique_flex (Subset.refl _) h i j)

end Rigidity.E3
