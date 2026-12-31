module

public import Rigidity.Euclidean3.Stress.FiberGram
public import Rigidity.Euclidean3.LocalRigidity.RankTransfer

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


/-- A stress of submaximal rank would give a compact family of pinned
placements. Freeing one measurement gives a one-dimensional space of
Gram matrices. The freed coordinate crosses its original value and must
take that value again, contradicting global rigidity. -/
theorem Parameterized.maximal (g : Parameterized G V p M)
    (size : 5 ≤ V.card) (hg : GGR G V) : M.rank = V.card - 4 := by
  have s := g.2.1
  apply le_antisymm (s.rank_bound g.1 (by omega))
  by_contra! lt
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < V.card by omega)
  have con := hg.connected size
  obtain ⟨S,c⟩ := chart g con ho
  have big := pinned_dim_lower s ho lt
  have dim := base_dim g c size hg ho
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S.erase none).card by
    rw [card_erase_of_mem c.total]; omega)
  obtain ⟨nz,is⟩ := mem_erase.mp hi
  let e : S := ⟨i,is⟩
  let A := S.erase i
  have total : none ∈ A := mem_erase.mpr ⟨Ne.symm nz,c.total⟩
  have dim' : Module.finrank ℝ (pinnedSpace M V o) = A.card + 4 := by
    rw [show A = S.erase i from rfl,card_erase_of_mem is]
    omega
  have reg (x) (h : x ∈ fiber A M o p) := g.regular c (erase_subset i S) h
  have span (x) (h : x ∈ fiber A M o p) := fiber_span s ho h big dim' (reg x h)
  have sur := g.regular c (Subset.refl S) (base_mem s S o)
  obtain ⟨q,hq,eq,diff⟩ := orbit_crossing (fiber_compact con ho total) (base_mem s A o)
    span (fun _ h => h.1.2.2) (stable A M o p) (slice dim' reg)
    (fun x => measure S x e) ((continuous_apply e).comp (measure_continuous S))
    (fun _ _ _ _ h => congrFun (gram_measure S h) e) (cross s e sur)
  apply diff
  apply gram_unique hg ho g c
  refine ⟨hq.1,funext fun j => ?_⟩
  by_cases same : j.val = i
  · rw [show j = e from Subtype.ext same]
    exact eq.trans (congrFun (base_mem s S o).2 e)
  exact congrFun hq.2 ⟨j.val,mem_erase.mpr ⟨same,j.property⟩⟩

theorem necessity : StressNecessity := by
  intro n G V size hg
  obtain ⟨x,N,g⟩ := exists_parameters G V
  exact ⟨x,g.1,N,g.2.1,g.maximal size hg⟩

end Rigidity.E3.GHT
