import Rigidity.StarInduct
open Function Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Rigidity
namespace Star
variable {n : ℕ} {G : Graph n}

def graphNet (G : Graph n) : Network n (Edge G) :=
  ⟨src,dst,fun e => e.property.1.ne⟩

theorem forest_colors (h : Forests G 3) : ∃ c, (graphNet G).Colors c := by
  obtain ⟨T,ac,cov,_⟩ := h
  choose c hc using fun e : Edge G => (cov (src e) (dst e)).mp e.property.2
  let D (e : Edge G) := (T (c e)).deleteEdges {s(src e,dst e)}
  let u (e : Edge G) (i : Fin n) : ℝ := if (D e).Reachable (src e) i then 1 else 0
  refine ⟨c,?_⟩
  intro k r
  refine ⟨∑ f ∈ univ.filter (fun e => c e = k), r f • u f,?_⟩
  intro e he
  change c e = k at he
  rw [map_sum,sum_eq_single e]
  · have hd : ¬ (D e).Reachable (src e) (dst e) :=
      (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (ac _) (hc e))).2
    rw [map_smul]
    simp [Network.jump,graphNet,u,hd,Reachable.refl]
  · intro f hf ne
    have eq : c e = c f := he.trans (mem_filter.mp hf).2.symm
    have adj : (D f).Adj (src e) (dst e) :=
      deleteEdges_adj.mpr ⟨eq ▸ hc e,fun hh => ne (edge_inj hh).symm⟩
    have iff : (D f).Reachable (src f) (src e) ↔ (D f).Reachable (src f) (dst e) :=
      ⟨fun a => a.trans adj.reachable,fun a => a.trans adj.symm.reachable⟩
    rw [map_smul]
    simp [Network.jump,graphNet,u,iff]
  · simp [he]

theorem small_independent {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 15)
    {x : Config n 3} (hx : AlgebraicGeneric x) (hf : Forests G 3) :
    IndependentAt G ((m:ℝ)+1) x := by
  by_cases hn : 5 ≤ n
  · obtain ⟨c,hc⟩ := forest_colors hf
    let s := fun (e : Edge G) (k : Fin 3) => Four.signs G m x (e,k)
    obtain ⟨y,g,_,hg,eq⟩ := Network.mixed_induction hn lo hi univ (graphNet G)
      (fun _ => True) c (fun _ => ⟨mem_univ _,mem_univ _⟩)
      (fun _ _ _ _ h => edge_inj h) hc s
    apply Four.generic_independent_of_witness m hx y
    apply fullRows_iff_surjective.mpr
    intro r
    obtain ⟨u,hu⟩ := hg r
    refine ⟨u,?_⟩
    funext e
    rw [← hu]
    change rate _ u e = edgeRate (g e) (u (src e) - u (dst e))
    rw [eq e trivial]
    simp [rate,edgeRate,Four.signedPower,Network.prescribed,graphNet,s,diff,mul_comm]
  · by_contra bad
    obtain ⟨S,hs,_⟩ := obstruction_three lo hx hf bad
    have h := hs.1
    have le := S.card_le_univ
    rw [Fintype.card_fin] at le
    omega
end Star

theorem integer_three : Targets.IntegerThree := by
  apply Star.integer_three_iff_small.mpr
  intro n _ G m lo hi x hx hf
  exact Star.small_independent lo hi hx hf
end Rigidity
