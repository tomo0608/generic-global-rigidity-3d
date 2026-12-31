module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorRank

@[expose] public section

/-! The rank axioms for the actual planar cofactor matrix. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V X : Finset (Fin n)} {p : Config n 2} {u : Config n 3} {F D : Pairs n}

def flex (p : Config n 2) (F : Pairs n) := LinearMap.ker (rows F p)

lemma mem_flex (fs : F ⊆ pairs V) :
    u ∈ flex p F ↔ ∀ e ∈ F, rate p u e.1 e.2 = 0 := by
  rw [flex,LinearMap.mem_ker]
  constructor
  · intro h e he
    exact (rows_apply fs p u ⟨e,he⟩).symm.trans (congrFun h _)
  exact fun h => funext fun e => (rows_apply fs p u e).trans (h _ e.property)

lemma rank_null (hp : AlgebraicGeneric p) (F : Pairs n) :
    cofactorRank F + Module.finrank ℝ (flex p F) = Module.finrank ℝ (Config n 3) := by
  rw [rank_eq hp]
  exact (rows F p).finrank_range_add_finrank_ker

lemma rank_bound (F : Pairs n) : cofactorRank F ≤ F.card := by
  obtain ⟨p,hp⟩ := generic n
  rw [rank_at hp]
  simpa using (cofactorMatrix F p).rank_le_card_height

lemma flex_anti (sub : F ⊆ D) (ds : D ⊆ pairs V) : flex p D ≤ flex p F :=
  fun _ h => (mem_flex (Subset.trans sub ds)).mpr fun e he => (mem_flex ds).mp h e (sub he)

lemma rank_inc (sub : F ⊆ D) (ds : D ⊆ pairs V) : cofactorRank F ≤ cofactorRank D := by
  obtain ⟨p,hp⟩ := generic n
  have h := Submodule.finrank_mono (flex_anti (p := p) sub ds)
  have f := rank_null hp F
  have d := rank_null hp D
  omega

lemma rank_strict (hp : AlgebraicGeneric p) (sub : F ⊆ D) (ds : D ⊆ pairs V)
    (hu : u ∈ flex p F) (out : u ∉ flex p D) :
    cofactorRank F < cofactorRank D := by
  apply lt_of_le_of_ne (rank_inc sub ds)
  intro eq
  have f := rank_null hp F
  have d := rank_null hp D
  have h : flex p D = flex p F :=
    Submodule.eq_of_le_of_finrank_eq (flex_anti sub ds) (by omega)
  exact out (h.symm ▸ hu)

lemma rank_submod (fs : F ⊆ pairs V) (ds : D ⊆ pairs V) :
    cofactorRank (F ∪ D) + cofactorRank (F ∩ D) ≤ cofactorRank F + cofactorRank D := by
  obtain ⟨p,hp⟩ := generic n
  have eq : flex p (F ∪ D) = flex p F ⊓ flex p D := by
    apply le_antisymm (le_inf (flex_anti subset_union_left (union_subset fs ds))
      (flex_anti subset_union_right (union_subset fs ds)))
    intro u hu
    apply (mem_flex (union_subset fs ds)).mpr
    intro e he
    exact (mem_union.mp he).elim ((mem_flex fs).mp hu.1 e) ((mem_flex ds).mp hu.2 e)
  have le : flex p F ⊔ flex p D ≤ flex p (F ∩ D) :=
    sup_le (flex_anti inter_subset_left fs) (flex_anti inter_subset_right ds)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (flex p F) (flex p D)
  rw [← eq] at dim
  have a := Submodule.finrank_mono le
  have b := rank_null hp F
  have c := rank_null hp D
  have d := rank_null hp (F ∪ D)
  have e := rank_null hp (F ∩ D)
  omega

end Rigidity.E3.Cofactor
