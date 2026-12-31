module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorClean
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorCompare

@[expose] public section

/-! Rank equality for the polynomial cofactor representation. A
dependent star either has a rigid quartet among its neighbours or
loses rank even after completing its neighbourhood. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


lemma short_star (hp : AlgebraicGeneric p) (fs : F ⊆ pairs (V.erase v))
    (ns : N ⊆ V.erase v) (small : N.card ≤ 5)
    (dep : inc p N v (flex p F) < N.card) :
    (∃ T ⊆ N, T.card = 4 ∧ width p T (flex p F) = 0) ∨
      width p N (flex p F) + 3 < N.card := by
  have nv : v ∉ N := fun h => (notMem_erase v V) (ns h)
  have low : min 3 N.card ≤ inc p N v (flex p F) :=
    radial hp nv (weak_plain hp fs nv (inc_le p N v (flex p F))).2.1
  have big : 4 ≤ N.card := by omega
  by_cases four : N.card = 4
  · exact .inl ⟨N,Subset.refl _,four,weak_low hp (weak_plain hp fs nv (by omega)) big⟩
  have size : N.card = 5 := by omega
  by_cases e : ∃ T ⊆ N, T.card = 4 ∧ width p T (flex p F) = 0
  · exact .inl e
  have act (i) (hi : i ∈ N) : 1 ≤ width p (N.erase i) (flex p F) := by
    by_contra! bad
    exact e ⟨_,erase_subset i N,by rw [card_erase_of_mem hi,size],by omega⟩
  right
  by_contra! bad
  have wide : 2 ≤ width p N (flex p F) := by omega
  obtain ⟨o,ho,c,m⟩ := (weak_plain hp fs nv (d := 4) (by omega)).centred hp size wide act
  have limit := marked_bound_two hp size ho c m
  exact clean hp (V.erase v) F fs N ns o ⟨size,ho,c,by rwa [inf_eq_left.mpr m],by omega⟩

theorem local_bound : LocalBound := by
  intro n G V v hv small dep
  obtain ⟨p,hp⟩ := generic n
  rw [graph_cost hp hv] at dep
  have fs : edges G (V.erase v) ⊆ pairs (V.erase v) := filter_subset _ _
  have ns : nbr G V v ⊆ V.erase v := nbr_subset
  rcases short_star hp fs ns small (Nat.lt_of_add_lt_add_left dep) with ⟨T,ts,h,z⟩|z
  · left
    refine ⟨T,ts,h,?_⟩
    rw [← cost_rank hp fs (pairs_mono (Subset.trans ts ns)),show cost p (flex p _) (pairs T) = 0 from z,
      zero_add]
  right
  rw [← cost_rank hp fs (pairs_mono ns)]
  unfold width at z
  omega

theorem equal_ranks (jt : Source.jt44) : EqualRanks := compare jt local_bound

end Rigidity.E3.Cofactor

namespace Rigidity.E3

theorem cjt45_of_jt44 (jt : Source.jt44) : Source.cjt45 :=
  Cofactor.cjt45_of_equal jt (Cofactor.equal_ranks jt)

theorem cjt63_of_jt44 (jt : Source.jt44) : Source.cjt63 :=
  Cofactor.cjt63_of_equal jt (Cofactor.equal_ranks jt)

end Rigidity.E3
