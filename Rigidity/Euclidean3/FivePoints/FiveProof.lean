module

public import Rigidity.Euclidean3.FivePoints.FiveProofSixFinish
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.Bad
public import Rigidity.Euclidean3.FivePoints.FiveProofTangent
public import Rigidity.Euclidean3.FivePoints.FiveProofIndependent

@[expose] public section

/-! Theorem 4, forward direction. All three local configurations
forced by the degree count contradict the minimality and motion tests. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V : Finset (Fin n)} {p q : Config n 4}
  {v i j w : Fin n}

theorem Minimal.inside (jt : Source.jt44) (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hv : v ∈ S) : 5 ≤ (nbr G V v).card := by
  by_contra! small
  have sz : (nbr G V v).card = 4 := le_antisymm (by omega) (c.at_least_four jt hp hv)
  have test := c.ext_test jt hp hv sz.le
  obtain ⟨q,m,nt⟩ := c.aff.2
  have act := fun {x y} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) =>
    moving_pair jt hp c.size c.aff.1 m nt hx hy ne
  have dis : Disjoint S (nbr G V v) := by
    refine disjoint_left.mpr fun i hi k => ?_
    obtain ⟨iv,e⟩ := mem_filter.mp k
    exact act hv hi e.ne (m.2 v i ⟨c.sub hv,iv,e⟩)
  apply c.bad (nbr G V v)
  apply lift_four jt hp c.size c.aff.1 m nt dis sz
  intro w hw i hi
  by_cases e : i = v
  · subst i
    obtain ⟨vw,a⟩ := mem_filter.mp hw
    exact m.2 w v ⟨vw,c.sub hv,a.symm⟩
  have t : i ∈ S.erase v := mem_erase.mpr ⟨e,hi⟩
  obtain ⟨j,k⟩ := card_pos.mp (show 0 < ((S.erase v).erase i).card by
    rw [card_erase_of_mem t,card_erase_of_mem hv,c.size]; decide)
  obtain ⟨ji,hj⟩ := mem_erase.mp k
  obtain ⟨jv,js⟩ := mem_erase.mp hj
  simpa only [sigma,add_comm] using
    fixed_inside hp c hv test t hj hw m (act hv js jv.symm) (act hi js ji.symm)

theorem Minimal.degree (jt : Source.jt44) (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hv : v ∈ V) : 5 ≤ (nbr G V v).card := by
  by_cases ins : v ∈ S
  · exact c.inside jt hp ins
  exact c.outside hp hv ins

theorem forward_of_jt44 (jt : Source.jt44) : FiveForward := by
  by_contra bad
  unfold FiveForward at bad
  push_neg at bad
  obtain ⟨n,G,p,hp,S,sz,af,h⟩ := bad
  have eq : restrict G univ = G := by ext; simp [restrict]
  have e : Counter G univ S p := ⟨subset_univ _,sz,by rwa [eq],by rwa [eq]⟩
  obtain ⟨H,V,c⟩ := minimal_exists jt hp e
  have deg : ∀ i ∈ V, 5 ≤ (nbr H V i).card := fun _ hi => c.degree jt hp hi
  have ind : ∀ i ∈ V, Five H V S i → ∀ j ∈ nbr H V i, ¬ Five H V S j :=
    fun _ hi h _ hj => c.independent jt hp hi h hj
  exact degree_obstruction c.sub c.size c.count deg ind
    (fun _ hi f => c.six jt hp hi f)
    (fun _ hi out d => c.seven jt hp hi out d)

/-- The common four-set in Theorem 4 exists. -/
theorem forward : FiveForward := forward_of_jt44 Bad.jt44

/-- Both directions of Theorem 4, including the polar converse. -/
theorem affineFive : Statement.affineFive := affineFive_iff.mpr forward

end Rigidity.E3.FiveProof
