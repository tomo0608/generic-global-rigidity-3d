module

public import Rigidity.Euclidean3.Stress.Conic

@[expose] public section

/-! CGT, Theorem 2.10 in dimension three. We start from a maximum-rank
stress, deform its bilinear form, then continue the new stress in a
neighbourhood of a generic placement. The implication from GHT here
does not use the implication from CGT in RankTransfer. -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 3}

theorem MaxStress.open_stable (hp : AlgebraicGeneric p) (size : 5 ≤ V.card)
    (maximal : MaxStress G V p) :
    ∃ U : Set (Config n 3), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U,
      rowRank (restrict G V) 2 q = 3 * V.card - 6 ∧ SuperStable G V q := by
  have hg := max_stress_sufficient hp size maximal
  obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (show 4 ≤ V.card by omega)
  obtain ⟨y,hy,M,s,pd,r⟩ := Gale.positive_stress hp size maximal
  obtain ⟨N,cn,atY,all⟩ := s.section_at hy
  have init : PositiveOff V W (N y) := by rw [atY]; exact s.positive_off hy sub sz pd r
  let U := {q : Config n 3 | rowRank (restrict G V) 2 q = 3 * V.card - 6 ∧ SuperStable G V q}
  have near : U ∈ 𝓝 y := by
    change ∀ᶠ q in 𝓝 y, q ∈ U
    filter_upwards [rank_near hy (restrict G V),full_span_near hy sz.ge,
      positive_off_near cn init] with q k a b
    have span : FullSpan V q := fun u c h => a u c (fun i m => h i (sub m))
    have eq := k.trans ((rank_at_generic hy G V).symm.trans (hg.rigid size).2)
    exact ⟨eq,span,no_conic_of_rank span size eq,_,all q,(all q).positive_rank sub sz a b⟩
  exact ⟨interior U,isOpen_interior,⟨y,mem_interior_iff_mem_nhds.mpr near⟩,fun q h => (show q ∈ U from interior_subset h)⟩

def StressNecessity : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → GGR G V →
    ∃ p : Config n 3, AlgebraicGeneric p ∧ MaxStress G V p

theorem cgt_of_necessity (h : StressNecessity) : Source.cgt210 := by
  intro n G V size hg
  obtain ⟨p,hp,m⟩ := h G V size hg
  exact m.open_stable hp size

theorem cgt_of_ghtRank (h : Source.ghtRank) : Source.cgt210 := by
  apply cgt_of_necessity
  intro n G V size hg
  obtain ⟨p,hp⟩ := generic_exists n
  exact ⟨p,hp,(h G V size p hp).mp hg⟩

theorem cgt_iff_ghtRank : Source.cgt210 ↔ Source.ghtRank :=
  ⟨fun h => ghtRank_of_cgt h,fun h => cgt_of_ghtRank h⟩

end Rigidity.E3
