import Rigidity.PlaneCofactor
open Matrix Function SimpleGraph Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {x : Config n 2} {p : ℝ}

def AxisWitness (G : Graph n) (p : ℝ) (k : Fin 2) (x : Config n 2) :=
  (∀ f : Edge G, delta (axis x k) f ≠ 0) ∧
  ∃ (e : Edge G) (W : Edge G → Config n 2) (a v : Fin (n - cc G - 1) → Fin n → ℝ),
    (stressTest (cofactor e W (weights G p x)) p (axis x k) a v).det ≠ 0

theorem axis_open (G : Graph n) (hp : 1 < p) (k : Fin 2) :
    IsOpen {z | AxisWitness G p k z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨nz,e,W,a,v,h⟩
  have c := stressTest_continuous (p := p) (M := fun y => cofactor e W (weights G p y))
    (x := z) (cofactor_ct hp e W) k nz a v
  have strict : ∀ᶠ y in 𝓝 z, ∀ f : Edge G, delta (axis y k) f ≠ 0 :=
    eventually_all.mpr fun f => (diff_cont (f,k)).continuousAt.eventually_ne (nz f)
  filter_upwards [strict,c.eventually_ne h] with y hn ht using ⟨hn,e,W,a,v,ht⟩

def flipAxes (x : Config n 2) : Config n 2 := fun i k => x i (Equiv.swap 0 1 k)

lemma flip_rate (x u : Config n 2) (p : ℝ) (e : Edge G) :
    rate (weights G p (flipAxes x)) (flipAxes u) e = rate (weights G p x) u e := by
  simp [rate,Fin.sum_univ_two,weights,diff,flipAxes,add_comm]

lemma flip_witness (h : AxisWitness G p 0 (flipAxes x)) : AxisWitness G p 1 x := by
  obtain ⟨nz,e,W,a,v,det⟩ := h
  have ax : axis (flipAxes x) 0 = axis x 1 := by funext i; simp [axis,flipAxes]
  rw [ax] at nz det
  refine ⟨nz,e,flipAxes ∘ W,a,v,?_⟩
  have mat : test (flipAxes ∘ W) (weights G p x) = test W (weights G p (flipAxes x)) := by
    ext i j
    have inv : flipAxes (flipAxes x) = x := by funext l k; simp [flipAxes]
    simpa only [test,of_apply,Function.comp_apply,inv] using flip_rate (flipAxes x) (W j) p i
  have cf : cofactor e (flipAxes ∘ W) (weights G p x) = cofactor e W (weights G p (flipAxes x)) := by
    apply LinearMap.ext
    intro r
    simp only [cofactor,LinearMap.coe_mk,AddHom.coe_mk,mat]
  rwa [cf]

theorem good_of_axes (hc : ForestCircuit G 2) (e : Edge G)
    (ind : IndependentAt (G.deleteEdges {s(src e,dst e)}) p x)
    (axes : ∀ k, AxisWitness G p k x) : GoodStress G p x := by
  obtain ⟨W,hW⟩ := cofactor_one e ind
  let L := cofactor e W (weights G p x)
  have eq : Equilibrium p x L := cofactor_eq hc e W _
  have nz : ∀ f : Edge G, ∀ k, delta (axis x k) f ≠ 0 := fun f k => (axes k).1 f
  refine ⟨nz,L,eq,(kernelLine_iff_rank eq e nz).mpr ?_⟩
  intro k
  obtain ⟨_,i,U,a,v,d⟩ := axes k
  let M := cofactor i U (weights G p x)
  let c := M (Pi.single e 1)
  have bal : Equilibrium p x M := cofactor_eq hc i U _
  have same : M = c • L := by
    apply LinearMap.ext
    intro r
    obtain ⟨u,t,rfl⟩ := split_basis e ind r
    change M _ = c • L _
    have h : L (Pi.single e 1) = 1 := hW
    rw [map_add,map_add,eq u,bal u,map_smul,map_smul,h]
    simp [c,mul_comm]
  have mat : stressTest M p (axis x k) a v = c • stressTest L p (axis x k) a v := by
    rw [same]
    rfl
  change (stressTest M p (axis x k) a v).det ≠ 0 at d
  rw [mat,det_smul] at d
  exact rank_of_test eq e k (fun f => nz f k) (right_ne_zero_of_mul d)

theorem dense_good_of_first_axis (hp : 1 < p) (hne : p ≠ 2) (hc : ForestCircuit G 2)
    (dense : Dense {z | AxisWitness G p 0 z}) : Dense {z | GoodStress G p z} := by
  have c : Continuous (flipAxes (n := n)) := by unfold flipAxes; fun_prop
  have second : Dense {z | AxisWitness G p 1 z} := by
    rw [dense_iff_inter_open]
    intro U op ne
    obtain ⟨x,hx⟩ := ne
    have inv (z : Config n 2) : flipAxes (flipAxes z) = z := by funext i k; simp [flipAxes]
    obtain ⟨y,hy,ay⟩ := dense.inter_open_nonempty _ (op.preimage c)
      ⟨flipAxes x,show flipAxes (flipAxes x) ∈ U by rwa [inv]⟩
    exact ⟨flipAxes y,hy,flip_witness (by rwa [inv])⟩
  have both := dense.inter_of_isOpen_right second (axis_open G hp 1)
  have all := (dense_universal n hp hne).inter_of_isOpen_right both
    ((axis_open G hp 0).inter (axis_open G hp 1))
  apply all.mono
  rintro z ⟨uz,az,bz⟩
  obtain ⟨e,_⟩ := az.2
  apply good_of_axes hc e (basis_delete hc e uz).1
  intro k
  fin_cases k
  · exact az
  · exact bz

theorem global_of_first_axis (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (dense : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 → Dense {z | AxisWitness C p 0 z}) :
    Global G p x :=
  global_of_dense_good hp hne hx two red
    (fun C sub hc => dense_good_of_first_axis hp hne hc (dense C sub hc))
end Rigidity.Plane
