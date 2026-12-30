import Rigidity.PlaneMinor
open Matrix Function SimpleGraph Filter Topology Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {x : Config n 2} {p : ℝ}

def cofactor (e : Edge G) (W : Edge G → Config n 2) (g : Slot G 2 → ℝ) : StressForm G where
  toFun r := ((test W g).updateCol e r).det
  map_add' := det_updateCol_add _ _
  map_smul' := det_updateCol_smul _ _

theorem cofactor_eq (hc : ForestCircuit G 2) (e : Edge G) (W : Edge G → Config n 2)
    (g : Slot G 2 → ℝ) (u : Config n 2) : cofactor e W g (rate g u) = 0 := by
  have a : (test W g).updateCol e (rate g u) = test (update W e u) g := by
    ext i j
    simp only [updateCol_apply,test,of_apply]
    by_cases h : j = e
    · subst j; simp
    · simp [h]
  change ((test W g).updateCol e (rate g u)).det = 0
  rw [a]
  exact of_not_not fun hn => hc.1 (necessary_forests (g := g) ⟨_,hn⟩)

theorem cofactor_ct (hp : 1 < p) (e : Edge G) (W : Edge G → Config n 2)
    (f : Config n 2 → Edge G → ℝ) (hf : ContinuousAt f x) :
    ContinuousAt (fun y => cofactor e W (weights G p y) (f y)) x := by
  have cd : Continuous (fun m : Matrix (Edge G) (Edge G) ℝ => m.det) := continuous_id.matrix_det
  apply cd.continuousAt.comp (f := fun y => (test W (weights G p y)).updateCol e (f y))
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [updateCol_apply]
  by_cases h : j = e
  · simp only [if_pos h]
    exact continuousAt_pi.mp hf i
  simp only [if_neg h,test,of_apply,rate]
  apply Continuous.continuousAt
  apply continuous_finset_sum
  intro k _
  exact ((continuous_slopeP hp).comp (diff_cont (i,k))).mul continuous_const

theorem split_basis (e : Edge G)
    (ind : IndependentAt (G.deleteEdges {s(src e,dst e)}) p x) (r : Edge G → ℝ) :
    ∃ u, ∃ t : ℝ, r = rowMap G p x u + t • (Pi.single e 1 : Edge G → ℝ) := by
  let D := G.deleteEdges {s(src e,dst e)}
  have le : D ≤ G := deleteEdges_le _
  obtain ⟨u,hu⟩ := fullRows_iff_surjective.mp ind (fun i => r (incl le i))
  refine ⟨u,r e - rowMap G p x u e,?_⟩
  funext i
  by_cases he : i = e
  · subst i; simp
  let j : Edge D := ⟨i.val,i.property.1,deleteEdges_adj.mpr ⟨i.property.2,
    fun bad => he (edge_inj bad)⟩⟩
  have eq : rowMap G p x u i = r i := congrFun hu j
  simp [Pi.single_apply,he,eq]

theorem cofactor_one (e : Edge G)
    (ind : IndependentAt (G.deleteEdges {s(src e,dst e)}) p x) :
    ∃ W, cofactor e W (weights G p x) (Pi.single e 1) = 1 := by
  choose W t h using fun j : Edge G => split_basis e ind (Pi.single j 1)
  let A := (test W (weights G p x)).updateCol e (Pi.single e 1)
  have off (i j : Edge G) (hi : i ≠ e) : A i j = (1 : Matrix (Edge G) (Edge G) ℝ) i j := by
    by_cases hj : j = e
    · simp [A,hj,updateCol_apply,Pi.single_apply,hi,one_apply]
    have q := congrFun (h j) i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.single_apply,if_neg hi,smul_zero,add_zero] at q
    rw [one_apply]
    simp only [A,updateCol_apply,if_neg hj]
    exact q.symm
  let I : Matrix (Edge G) (Edge G) ℝ := 1
  have m : A = I.updateRow e (∑ j, A e j • I j) := by
    ext i j
    by_cases hi : i = e
    · simp [hi,I,Finset.sum_apply,one_apply]
    · simpa [hi,I] using off i j hi
  refine ⟨W,?_⟩
  change A.det = 1
  conv_lhs => rw [m,det_updateRow_sum]
  simp [A,I,updateCol_apply]

theorem extend_stress (hp : 1 < p) (hc : ForestCircuit G 2) (e : Edge G)
    (ind : IndependentAt (G.deleteEdges {s(src e,dst e)}) p x)
    {L : StressForm G} (eq : Equilibrium p x L) :
    ∃ M : Config n 2 → StressForm G, M x = L ∧ (∀ y, Equilibrium p y (M y)) ∧
      ∀ f : Config n 2 → Edge G → ℝ, ContinuousAt f x →
        ContinuousAt (fun y => M y (f y)) x := by
  obtain ⟨W,hW⟩ := cofactor_one e ind
  let c := L (Pi.single e 1)
  let M := fun y : Config n 2 => c • cofactor e W (weights G p y)
  have bal (y) : Equilibrium p y (M y) := by
    intro u
    change c • cofactor e W (weights G p y) (rate (weights G p y) u) = 0
    rw [cofactor_eq hc,smul_zero]
  refine ⟨M,?_,bal,fun f hf => (continuousAt_const (y := c)).smul (cofactor_ct hp e W f hf)⟩
  apply LinearMap.ext
  intro r
  obtain ⟨u,t,rfl⟩ := split_basis e ind r
  have h : M x (Pi.single e 1) = L (Pi.single e 1) := by simp [M,hW,c]
  rw [map_add,map_add,bal x u,eq u,map_smul,map_smul,h]

theorem interior_of_stress_tests (hp : 1 < p) (hc : ForestCircuit G 2) (e : Edge G)
    (ind : IndependentAt (G.deleteEdges {s(src e,dst e)}) p x)
    (nz : ∀ f : Edge G, ∀ k, delta (axis x k) f ≠ 0)
    {L : StressForm G} (eq : Equilibrium p x L)
    (tests : ∀ k, ∃ a v : Fin (n - cc G - 1) → Fin n → ℝ,
      (stressTest L p (axis x k) a v).det ≠ 0) :
    x ∈ interior {z | GoodStress G p z} := by
  obtain ⟨M,hM,bal,ct⟩ := extend_stress hp hc e ind eq
  apply stress_interior_of_tests e ct (Eventually.of_forall bal) nz
  rwa [hM]

theorem tests_of_rank {L : StressForm G} {u : Fin n → ℝ} {m : ℕ}
    (rank : stressRank L p u = m) :
    ∃ a v : Fin m → Fin n → ℝ, stressTest L p u a v = 1 := by
  let A := stressOp L p u
  let V := LinearMap.range A
  let b := Module.finBasisOfFinrankEq ℝ V rank
  obtain ⟨B,hB⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  choose v hv using fun j => (b j).property
  choose a ha using fun i => (Module.evalEquiv ℝ (Fin n → ℝ)).surjective ((b.coord i).comp B)
  refine ⟨a,v,?_⟩
  ext i j
  change A (v j) (a i) = _
  have h : A (v j) = (b j).val := hv j
  rw [h]
  change Module.evalEquiv ℝ (Fin n → ℝ) (a i) (b j).val = _
  rw [ha,LinearMap.comp_apply,show B (b j).val = b j from LinearMap.congr_fun hB _]
  simp [one_apply,Finsupp.single_apply,eq_comm]

theorem interior_of_good (hp : 1 < p) (hc : ForestCircuit G 2) (e : Edge G)
    (ind : IndependentAt (G.deleteEdges {s(src e,dst e)}) p x) (good : GoodStress G p x) :
    x ∈ interior {z | GoodStress G p z} := by
  obtain ⟨nz,L,eq,line⟩ := good
  apply interior_of_stress_tests hp hc e ind nz eq
  intro k
  obtain ⟨a,v,h⟩ := tests_of_rank ((kernelLine_iff_rank eq e nz).mp line k)
  exact ⟨a,v,by rw [h,det_one]; exact one_ne_zero⟩

theorem dense_interior_good (hp : 1 < p) (hne : p ≠ 2) (hc : ForestCircuit G 2)
    (dense : Dense {z : Config n 2 | GoodStress G p z}) :
    Dense (interior {z : Config n 2 | GoodStress G p z}) := by
  have ex : Nonempty (Edge G) := by
    by_contra bad
    exact hc.1 (free_iff_forests.mp ⟨fun _ => 0,fullRows_iff_surjective.mpr
      (fun _ => ⟨0,funext fun e => (bad ⟨e⟩).elim⟩)⟩)
  obtain ⟨e⟩ := ex
  let D := G.deleteEdges {s(src e,dst e)}
  let V := {z : Config n 2 | IndependentAt D p z}
  have op : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ h => independent_open hp h
  rw [dense_iff_inter_open]
  intro U ou nu
  obtain ⟨z,hz,h⟩ := (dense_universal n hp hne).inter_open_nonempty U ou nu
  have hz' : z ∈ V := (basis_delete hc e h).1
  obtain ⟨y,⟨yu,yv⟩,yg⟩ := dense.inter_open_nonempty _ (ou.inter op) ⟨z,hz,hz'⟩
  exact ⟨y,yu,interior_of_good hp hc e yv yg⟩

theorem global_of_dense_good (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (dense : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 →
      Dense {z : Config n 2 | GoodStress C p z}) : Global G p x :=
  global_of_stress hp hne hx two red
    (fun C sub hc => dense_interior_good hp hne hc (dense C sub hc))
end Rigidity.Plane
