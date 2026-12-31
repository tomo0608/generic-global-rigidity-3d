module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorReduce
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorSaturate

@[expose] public section

/-! A minimal graph with a marked obstruction admits an exterior
vertex of degree at most five. Reducing that star contradicts minimality. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V N S T : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {F D : Pairs n} {v i j k l o : Fin n} {M K W : Submodule ℝ (Config n 3)}


lemma clean (hp : AlgebraicGeneric p) (V : Finset (Fin n)) : Clean p V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro F fs S ss o h
    obtain ⟨G,ind,old,eq,span,star,sp⟩ := Saturation.prepare fs ss h.size h.member
      (h.spokes hp fs ss) (h.leaves hp fs ss)
    have ev : edges G V ⊆ pairs V := filter_subset _ _
    have ss' := pairs_mono ss
    have sub : flex p (edges G V) ≤ flex p F := by
      have k := rank_equal_flex hp (union_subset fs ev) subset_union_right old
      rw [← k]
      exact flex_anti subset_union_left (union_subset fs ev)
    have wf : width p S (flex p F) + cofactorRank F = cofactorRank (F ∪ pairs S) :=
      cost_rank hp fs ss'
    have we : width p S (flex p (edges G V)) + cofactorRank (edges G V) =
        cofactorRank (edges G V ∪ pairs S) := cost_rank hp ev ss'
    have r := h.extend sub (by omega)
    have big := card_le_card ss
    rw [h.size] at big
    have full := clique_full (show 3 ≤ V.card by omega)
    obtain ⟨v,hv,small⟩ := Saturation.exterior ss h.size ind star r.low r.bound (by omega)
    obtain ⟨hv,out⟩ := mem_sdiff.mp hv
    have sv : S ⊆ V.erase v := fun i hi => mem_erase.mpr ⟨fun a => out (a ▸ hi),ss hi⟩
    have es : edges G S ⊆ edges G (V.erase v) := filter_subset_filter _ (pairs_mono sv)
    have c : Centre p S o (flex p (edges G (V.erase v))) := by
      intro i hi z
      exact mem_bar.mp (flex_anti (Subset.trans (sp i hi) es) (filter_subset _ _) z.property)
    rw [graph_pin p hv] at r
    exact no_lift hp (ih _ (erase_ssubset hv)) (filter_subset _ _) sv nbr_subset small c r

end Rigidity.E3.Cofactor
