module

public import Rigidity.Geometry
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

noncomputable section
open Set Filter Topology
namespace Rigidity

/-- Ordered exponential field terms in variables indexed by ι, with a named exponent. -/
inductive Term (ι : Type) where
  | var : ι → Term ι
  | rat : ℚ → Term ι
  | exponent : Term ι
  | add : Term ι → Term ι → Term ι
  | neg : Term ι → Term ι
  | mul : Term ι → Term ι → Term ι
  | exp : Term ι → Term ι

def Term.eval {ι : Type} (p : ℝ) (v : ι → ℝ) : Term ι → ℝ
  | .var i => v i
  | .rat r => r
  | .exponent => p
  | .add s t => s.eval p v + t.eval p v
  | .neg s => -s.eval p v
  | .mul s t => s.eval p v * t.eval p v
  | .exp s => Real.exp (s.eval p v)

inductive Formula : Type → Type 1 where
  | eq {ι} : Term ι → Term ι → Formula ι
  | lt {ι} : Term ι → Term ι → Formula ι
  | conj {ι} : Formula ι → Formula ι → Formula ι
  | neg {ι} : Formula ι → Formula ι
  | ex {ι} : Formula (Option ι) → Formula ι

def Formula.holds (p : ℝ) : {ι : Type} → Formula ι → (ι → ℝ) → Prop
  | _, .eq a b, v => a.eval p v = b.eval p v
  | _, .lt a b, v => a.eval p v < b.eval p v
  | _, .conj a b, v => a.holds p v ∧ b.holds p v
  | _, .neg a, v => ¬ a.holds p v
  | _, .ex a, v => ∃ t : ℝ, a.holds p (fun i => Option.elim i t v)

variable {n d : ℕ} {x : Config n d} {p : ℝ} {G : Graph n}

def flat (x : Config n d) (i : Fin n × Fin d) := x i.1 i.2

def AlgebraicGeneric (x : Config n d) := AlgebraicIndependent ℚ (flat x)

/-- Definable full dimension is expressed by nonempty interior in the ambient space. -/
def PGeneric (p : ℝ) (x : Config n d) : Prop :=
  ∀ φ : Formula (Fin n × Fin d), φ.holds p (flat x) →
    (interior {v | φ.holds p v}).Nonempty

theorem PGeneric.injective (h : PGeneric p x) : Function.Injective (flat x) := by
  intro i j hij
  by_contra ne
  obtain ⟨v, hv⟩ := h (.eq (.var i) (.var j)) hij
  change v ∈ interior {u : Fin n × Fin d → ℝ | u i = u j} at hv
  have eq : v i = v j := (interior_subset (s := {u : Fin n × Fin d → ℝ | u i = u j}) hv)
  let f := fun t : ℝ => Function.update v i t
  have cf : Continuous f := by
    apply continuous_pi
    intro l
    by_cases hli : l = i
    · subst l
      simp [f, continuous_id']
    · simp [f, Function.update_of_ne hli, continuous_const]
  have pre : ∀ᶠ t in 𝓝 (v i), f t i = f t j := by
    have lim : Tendsto f (𝓝 (v i)) (𝓝 v) := by
      simpa [f] using cf.continuousAt (x := v i) |>.tendsto
    exact lim.eventually (mem_interior_iff_mem_nhds.mp hv)
  obtain ⟨t, ht, hne⟩ := ((pre.filter_mono (nhdsWithin_le_nhds :
    𝓝[≠] (v i) ≤ 𝓝 (v i))).and (eventually_mem_nhdsWithin)).exists
  simp [f, Function.update_of_ne (Ne.symm ne)] at ht
  exact hne (ht.trans eq.symm)

theorem PGeneric.coord (h : PGeneric p x) (k : Fin d) :
    Function.Injective fun i => x i k := by
  intro i j eq
  exact congrArg Prod.fst (h.injective (a₁ := (i,k)) (a₂ := (j,k)) eq)

theorem plane_global_necessary {X : Config n 2} (hn : 3 ≤ n) (hp : 1 < p)
    (hx : PGeneric p X) (hg : Global G p X) : TwoConnected G :=
  global_twoConnected hn hp 0 (hx.coord 0) hg

end Rigidity
