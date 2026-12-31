module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadCluster

@[expose] public section

/-! Dimension accounting with inactive labels. The dimension difference
automatically cancels their free coordinates. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {F : Form n} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {w : Fin n}

namespace Cluster
variable {L : Fin n → Config n 4 →ₗ[ℝ] Mat4} (c : Cluster F G V S U p w L)
include c

lemma wmem : w ∈ V \ U := by
  obtain ⟨i,h⟩ := c.nonempty
  exact mem_sdiff.mpr ⟨((c.stars i h).adj).2.1,fun k => (mem_filter.mp (c.sub k)).2.ne rfl⟩

lemma oldsize : ((V \ U).erase w).card + 6 = V.card := by
  have vs : U ⊆ V := Subset.trans c.sub (filter_subset _ _)
  have k := card_sdiff_add_card_eq_card vs
  have p := card_pos.mpr (show (V \ U).Nonempty from ⟨_,c.wmem⟩)
  rw [card_erase_of_mem c.wmem]
  rw [c.size] at k
  omega

omit c in
lemma neighbours : nbr G (V \ U) w = nbr G V w \ U := by
  ext i
  simp only [nbr,mem_filter,mem_sdiff]
  tauto

lemma bottom :
    finrank ℝ (domain F G ((V \ U).erase w) S p) ≤
      finrank ℝ (cliqueSpace ((V \ U).erase w) p) + 9 := by
  obtain ⟨i,hi⟩ := c.nonempty
  have s := c.stars i hi
  have vs : U ⊆ V := Subset.trans c.sub (filter_subset _ _)
  have k := rank_remove G vs (fun j hj => (c.stars j hj).degreeFive.le)
  rw [c.size] at k
  have d := rank_erase_lower G _ c.wmem
  rw [neighbours,card_sdiff_of_subset c.sub,c.degree,c.size] at d
  have sub : (V \ U).erase w ⊆ V.erase i := by
    intro j hj
    obtain ⟨a,b⟩ := mem_sdiff.mp (mem_erase.mp hj).2
    exact mem_erase.mpr ⟨fun e => b (e.symm ▸ hi),a⟩
  obtain ⟨r,m,no⟩ := s.marked.deleted s.hv s.out (H := G) le_rfl (fun _ m => restrict_motion m _)
  have mr : Motion (restrict G ((V \ U).erase w)) p r :=
    ⟨m.1,fun a b e => m.2 a b ⟨sub e.1,sub e.2.1,e.2.2⟩⟩
  have z := c.oldsize
  have t := c.at_least_twelve
  have a := domain_bound s.hp (by omega : 5 ≤ ((V \ U).erase w).card) mr no
  have b := s.ind
  have e := s.count
  omega

end Cluster
end Rigidity.E3.Bad
