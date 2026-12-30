import Rigidity.PlaneCoefficients
open Module Function Filter Topology
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {p : ℝ} {x : Config n 2}

def project (k : Fin 2) : Config n 2 →L[ℝ] Config n 1 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ =>
    (ContinuousLinearMap.proj k : Point 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Config n 2 →L[ℝ] Point 2)

def block (G : Graph n) (p : ℝ) (k : Fin 2) (x : Config n 2) :=
  (derivAll G p (project k x)).comp (project k)

lemma coord_eq (G : Graph n) (p : ℝ) (k : Fin 2) (x : Config n 2) :
    coord G p k x = measurements G p (project k x) := by
  funext e
  simp [coord,delta,axis,measurements,measureP,project]

lemma coord_deriv (G : Graph n) (hp : 1 < p) (k : Fin 2) (x : Config n 2) :
    HasFDerivAt (coord G p k) (block G p k x) x := by
  rw [show coord G p k = measurements G p ∘ project k from funext (coord_eq G p k)]
  exact (all_strict hp).hasFDerivAt.comp x (project k).hasFDerivAt

lemma coord_sum (G : Graph n) (p : ℝ) (x : Config n 2) :
    coord G p 0 x + coord G p 1 x = measurements G p x := by
  funext e
  simp [coord,axis,delta,measurements,measureP,Fin.sum_univ_two]

lemma block_sum (G : Graph n) (hp : 1 < p) (x : Config n 2) :
    block G p 0 x + block G p 1 x = derivAll G p x := by
  apply ((coord_deriv G hp 0 x).add (coord_deriv G hp 1 x)).unique
  exact (all_strict hp).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun y => coord_sum G p y)

lemma deriv_range {d : ℕ} (G : Graph n) (hp : 1 < p) (z : Config n d) :
    LinearMap.range (derivAll G p z).toLinearMap = LinearMap.range (rowMap G p z) := by
  have eq : (derivAll G p z).toLinearMap = p • rowMap G p z := by
    apply LinearMap.ext
    intro u
    exact funext (deriv_apply u)
  rw [eq,LinearMap.range_smul _ _ (by linarith)]

lemma block_bound (G : Graph n) (hp : 1 < p) (x : Config n 2) (k : Fin 2) :
    finrank ℝ (LinearMap.range (block G p k x).toLinearMap) ≤ n - cc G := by
  have le : LinearMap.range (block G p k x).toLinearMap ≤
      LinearMap.range (derivAll G p (project k x)).toLinearMap := by
    rintro _ ⟨u,rfl⟩
    exact ⟨project k u,rfl⟩
  rw [deriv_range _ hp] at le
  exact (Submodule.finrank_mono le).trans (by simpa [rowRank] using component_bound G p (project k x))

lemma block_self (G : Graph n) (hp : 1 < p) (x : Config n 2) (k : Fin 2) :
    coord G p k x ∈ LinearMap.range (block G p k x).toLinearMap := by
  refine ⟨p⁻¹ • x,?_⟩
  have eq : block G p k x x = p • coord G p k x := by
    funext e
    change derivAll G p (project k x) (project k x) e = _
    rw [deriv_apply]
    simp only [rate,Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul]
    exact congrArg (p * ·) (slope_mul_self hp (delta (axis x k) e))
  change block G p k x _ = _
  rw [map_smul,eq,inv_smul_smul₀ (by linarith : p ≠ 0)]

lemma block_split (G : Graph n) (p : ℝ) (x z : Config n 2) :
    ∃ l r, block G p 0 x l = block G p 0 x z ∧ block G p 1 x l = 0 ∧
      block G p 0 x r = 0 ∧ block G p 1 x r = block G p 1 x z := by
  have h0 : project 0 (first z) = project 0 z := by funext i k; rfl
  have h1 : project 1 (first z) = 0 := by funext i k; rfl
  refine ⟨first z,z - first z,?_⟩
  simp only [block,ContinuousLinearMap.comp_apply,h0,h1,map_zero,map_sub,sub_self,sub_zero]
  simp

attribute [local instance] compType
lemma two_edges_bound (e f : Edge G) (h : e ≠ f) : 2 ≤ n - cc G := by
  have aux : ∃ a b, G.Adj a b ∧ a ≠ src f ∧ a ≠ dst f := by
    by_cases a : src e = src f ∨ src e = dst f
    · by_cases b : dst e = src f ∨ dst e = dst f
      · exfalso
        have he : src e < dst e := e.property.1
        have hf : src f < dst f := f.property.1
        apply h
        apply edge_inj
        rw [show src e = src f by omega,show dst e = dst f by omega]
      exact ⟨_,_,e.property.2.symm,not_or.mp b⟩
    exact ⟨_,_,e.property.2,not_or.mp a⟩
  obtain ⟨a,b,hab,ha,hb⟩ := aux
  let S := (Finset.univ.erase a).erase (src f)
  have sur : Surjective (fun i : ↥S => G.connectedComponentMk i.val) := by
    intro c
    obtain ⟨i,rfl⟩ := component_surj G c
    have alt (j : Fin n) (hj : j ≠ a) :
        ∃ k : ↥S, G.connectedComponentMk k.val = G.connectedComponentMk j := by
      by_cases eq : j = src f
      · subst j
        exact ⟨⟨dst f,by simp [S,hb.symm,show dst f ≠ src f from f.property.1.ne.symm]⟩,
          SimpleGraph.ConnectedComponent.sound f.property.2.symm.reachable⟩
      exact ⟨⟨j,by simp [S,hj,eq]⟩,rfl⟩
    by_cases eq : i = a
    · subst i
      obtain ⟨k,hk⟩ := alt b hab.ne.symm
      exact ⟨k,hk.trans (SimpleGraph.ConnectedComponent.sound hab.symm.reachable)⟩
    exact alt i eq
  have bound : cc G ≤ Fintype.card ↥S := Fintype.card_le_of_surjective _ sur
  rw [Fintype.card_coe,show S = (Finset.univ.erase a).erase (src f) from rfl,
    Finset.card_erase_of_mem (by simp [ha.symm]),Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ,Fintype.card_fin] at bound
  have pos : 0 < cc G := by
    letI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk a⟩
    exact Fintype.card_pos
  omega
end Rigidity.Plane
