module

public import Rigidity.Smooth

@[expose] public section

open Set
open scoped Classical
noncomputable section
namespace Rigidity

theorem simultaneous_noninteger (n d : ℕ) {p : ℝ} (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) :
    ∃ U : Set (Config n d), IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∀ G : Graph n, MaxRank G p x ∧
        (IndependentAt G p x ↔ Forests G d) ∧
        IsGreatest {r : ℕ | ∃ H : Graph n, H ≤ G ∧ Forests H d ∧ Fintype.card (Edge H) = r}
          (rowRank G p x) := by
  let I := {G : Graph n // Forests G d}
  let V := fun i : I => {x : Config n d | IndependentAt i.val p x}
  have ho (i : I) : IsOpen (V i) := isOpen_iff_mem_nhds.mpr fun _ h => independent_open hp h
  have hd (i : I) : Dense (V i) := dense_independent hs i.property
  refine ⟨⋂ i, V i,isOpen_iInter_of_finite ho,dense_iInter_of_isOpen ho hd,?_⟩
  intro x hx G
  have suff (H : Graph n) (hf : Forests H d) : IndependentAt H p x := mem_iInter.mp hx ⟨H,hf⟩
  refine ⟨fun _ => rank_le_of_transfer fun H _ hi => suff H (necessary_forests hi),
    ⟨necessary_forests,suff G⟩,?_⟩
  obtain ⟨H,le,spanH,ind⟩ := basis_rows G p x
  refine ⟨⟨H,le,necessary_forests ind,?_⟩,?_⟩
  · exact (rank_independent ind).symm.trans (le_antisymm (rank_mono le) (rank_mono_spans spanH))
  · rintro r ⟨K,sub,hf,rfl⟩
    rw [← rank_independent (suff K hf)]
    exact rank_mono sub
end Rigidity
