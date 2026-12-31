module

public import Rigidity.Euclidean3.Stress.OrbitBasic

@[expose] public section

/-! A closed set of representatives suffices for local openness.
On an open patch of unique representatives, an image is open because
its complement is the image of a compact set. -/
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace Rigidity.E3.Orbit

lemma chart_of_representatives {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {f : Y → Z} (cf : Continuous f) {K U : Set Y}
    (compact : IsCompact K) (sur : ∀ z, ∃ y ∈ K, f y = z)
    (op : IsOpen U) (sub : U ⊆ K)
    (unique : ∀ x ∈ U, ∀ y ∈ K, f x = f y → x = y)
    {x : Y} (m : x ∈ U) (h : LineChart x) : LineChart (f x) := by
  obtain ⟨c,B,rfl,bo,zero,inj,cont,openMap⟩ := h
  obtain ⟨W,ws,wo,w0⟩ := mem_nhds_iff.mp
    ((cont 0 zero).preimage_mem_nhds (op.mem_nhds m))
  refine ⟨f ∘ c,B ∩ W,rfl,bo.inter wo,⟨zero,w0⟩,?_,?_,?_⟩
  · intro a ha b hb e
    exact inj ha.1 hb.1 (unique _ (ws ha.2) _ (sub (ws hb.2)) e)
  · exact fun t ht => cf.continuousAt.comp (cont t ht.1)
  intro S ss so
  have oc := openMap S (ss.trans inter_subset_left) so
  have eq : (f ∘ c) '' S = (f '' (K \ c '' S))ᶜ := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩ ⟨y,⟨hy,out⟩,e⟩
      exact out ⟨t,ht,unique _ (ws (ss ht).2) _ hy e.symm⟩
    intro hz
    obtain ⟨y,hy,rfl⟩ := sur z
    have mem : y ∈ c '' S := by_contra fun out => hz ⟨y,⟨hy,out⟩,rfl⟩
    obtain ⟨t,ht,rfl⟩ := mem
    exact ⟨t,ht,rfl⟩
  rw [eq]
  exact ((compact.diff oc).image cf).isClosed.isOpen_compl

/-- The compact quotient is realized inside a finite-dimensional space
by Gram matrices. -/
abbrev Space {n : ℕ} (X : Set (Config n 3)) := ↥(gram '' X)

def project {n : ℕ} (X : Set (Config n 3)) (x : X) : Space X :=
  ⟨gram x.val,x.val,x.property,rfl⟩

lemma continuous_project {n : ℕ} (X : Set (Config n 3)) : Continuous (project X) :=
  (gram_continuous.comp continuous_subtype_val).subtype_mk _

lemma project_surjective {n : ℕ} (X : Set (Config n 3)) : Function.Surjective (project X) := by
  rintro ⟨g,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

lemma factor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    (g : X → Y) (cg : Continuous g) (sur : Function.Surjective g)
    (f : X → ℝ) (cf : Continuous f) (inv : ∀ x y, g x = g y → f x = f y) :
    ∃ h : Y → ℝ, Continuous h ∧ ∀ x, h (g x) = f x := by
  choose s hs using sur
  have e (x) : f (s (g x)) = f x := inv _ _ (hs _)
  refine ⟨f ∘ s,?_,e⟩
  apply (cg.isClosedMap.isQuotientMap cg (fun y => ⟨s y,hs y⟩)).continuous_iff.mpr
  rw [show (f ∘ s) ∘ g = f from funext e]
  exact cf

end Rigidity.E3.Orbit
