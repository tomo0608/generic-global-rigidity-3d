import Rigidity.PlaneSard
open Module Function SimpleGraph Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
attribute [local instance] compType
variable {n : ℕ} {G : Graph n} {x : Config n 2} {p : ℝ} {L : StressForm G}

def stressOp (L : StressForm G) (p : ℝ) (u : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) →ₗ[ℝ] ℝ) where
  toFun v := {
    toFun := laplace L p u v
    map_add' := by
      intro a b
      unfold laplace
      rw [← map_add]
      congr 1
      funext e
      simp only [delta,Pi.add_apply]
      ring
    map_smul' := by
      intro c a
      change laplace L p u v (c • a) = c • laplace L p u v a
      unfold laplace
      rw [← map_smul]
      congr 1
      funext e
      simp only [delta,Pi.smul_apply,smul_eq_mul]
      ring }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro v
    change laplace L p u (a+b) v = laplace L p u a v + laplace L p u b v
    unfold laplace
    rw [← map_add]
    congr 1
    funext e
    simp only [delta,Pi.add_apply]
    ring
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro v
    change laplace L p u (c • a) v = c • laplace L p u a v
    unfold laplace
    rw [← map_smul]
    congr 1
    funext e
    simp only [delta,Pi.smul_apply,smul_eq_mul]
    ring

def trivialModes (G : Graph n) (u : Fin n → ℝ) :
    ((G.ConnectedComponent → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun t i := t.1 (G.connectedComponentMk i) + t.2 * u i
  map_add' := by intros; funext i; simp; ring
  map_smul' := by intros; funext i; simp; ring

lemma modes_delta (u : Fin n → ℝ) (t) (e : Edge G) :
    delta (trivialModes G u t) e = t.2 * delta u e := by
  have eq : G.connectedComponentMk (src e) = G.connectedComponentMk (dst e) :=
    ConnectedComponent.sound e.property.2.reachable
  simp [delta,trivialModes,eq]
  ring

lemma modes_rank (u : Fin n → ℝ) (e : Edge G) (nz : delta u e ≠ 0) :
    finrank ℝ (LinearMap.range (trivialModes G u)) = cc G + 1 := by
  have inj : Injective (trivialModes G u) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro t ht
    have h := modes_delta u t e
    rw [ht,show delta 0 e = 0 by simp [delta]] at h
    have z := (mul_eq_zero.mp h.symm).resolve_right nz
    refine Prod.ext ?_ z
    funext c
    obtain ⟨i,rfl⟩ := component_surj G c
    simpa [trivialModes,z] using congrFun ht i
  rw [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_pi,finrank_self]

lemma modes_iff (u v : Fin n → ℝ) :
    v ∈ LinearMap.range (trivialModes G u) ↔
      ∃ c : ℝ, ∀ e : Edge G, delta v e = c * delta u e := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.2,modes_delta u t⟩
  rintro ⟨c,h⟩
  choose rep hr using component_surj G
  let f := fun i => v i - c * u i
  have same (e : Edge G) : f (src e) = f (dst e) := by
    have q := h e
    unfold delta at q
    unfold f
    linarith
  refine ⟨(f ∘ rep,c),?_⟩
  funext i
  have r : f (rep (G.connectedComponentMk i)) = f i := by
    apply constant_of_reachable (ConnectedComponent.exact (hr _))
    intro a b adj
    rcases lt_or_gt_of_ne adj.ne with lt|gt
    · exact same ⟨(a,b),lt,adj⟩
    · exact (same ⟨(b,a),gt,adj.symm⟩).symm
  change f (rep (G.connectedComponentMk i)) + c * u i = v i
  rw [r]
  exact sub_add_cancel _ _

def stressRank (L : StressForm G) (p : ℝ) (u : Fin n → ℝ) :=
  finrank ℝ (LinearMap.range (stressOp L p u))

lemma modes_sub (eq : Equilibrium p x L) (k : Fin 2)
    (nz : ∀ e : Edge G, delta (axis x k) e ≠ 0) :
    LinearMap.range (trivialModes G (axis x k)) ≤ LinearMap.ker (stressOp L p (axis x k)) := by
  intro v hv
  obtain ⟨c,h⟩ := (modes_iff _ _).mp hv
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro a
  change laplace L p (axis x k) v a = 0
  have q : laplace L p (axis x k) v a = c • laplace L p (axis x k) (axis x k) a := by
    unfold laplace
    rw [← map_smul]
    congr 1
    funext e
    rw [h e,Pi.smul_apply,smul_eq_mul]
    ring
  rw [q,laplace_axis eq k nz,smul_zero]

theorem kernelLine_iff_rank (eq : Equilibrium p x L) (e : Edge G)
    (nz : ∀ f : Edge G, ∀ k, delta (axis x k) f ≠ 0) :
    KernelLine L p x ↔ ∀ k, stressRank L p (axis x k) = n - cc G - 1 := by
  have sub (k) := modes_sub eq k (fun f => nz f k)
  have dim (k) := modes_rank (axis x k) e (nz e k)
  have sum (k) : stressRank L p (axis x k) +
      finrank ℝ (LinearMap.ker (stressOp L p (axis x k))) = n := by
    simpa [stressRank] using (stressOp L p (axis x k)).finrank_range_add_finrank_ker
  constructor
  · intro h k
    have same := le_antisymm (sub k) (by
      intro v hv
      exact (modes_iff _ _).mpr (h k v (fun a => LinearMap.congr_fun (LinearMap.mem_ker.mp hv) a)))
    have q := sum k
    rw [← same,dim k] at q
    omega
  · intro rank k v hv
    have same := Submodule.eq_of_le_of_finrank_eq (sub k) (by
      have a := Submodule.finrank_mono (sub k)
      have b := dim k
      have c := sum k
      have d := rank k
      omega)
    apply (modes_iff _ _).mp
    rw [same]
    exact LinearMap.mem_ker.mpr (LinearMap.ext hv)

theorem global_of_stress_rank (hp : 1 < p) (hne : p ≠ 2) (hx : PGeneric p x)
    (two : TwoConnected G) (red : Redundant G 2)
    (rank : ∀ C : Graph n, C ≤ G → ForestCircuit C 2 →
      Dense (interior {z : Config n 2 | (∀ f : Edge C, ∀ k, delta (axis z k) f ≠ 0) ∧
        ∃ L : StressForm C, Equilibrium p z L ∧
          ∀ k, stressRank L p (axis z k) = n - cc C - 1})) : Global G p x := by
  apply global_of_stress hp hne hx two red
  intro C sub hc
  apply (rank C sub hc).mono
  apply interior_mono
  rintro z ⟨nz,L,eq,r⟩
  refine ⟨nz,L,eq,?_⟩
  by_cases h : Nonempty (Edge C)
  · exact (kernelLine_iff_rank eq h.some nz).mpr r
  exact fun _ _ _ => ⟨0,fun e => (h ⟨e⟩).elim⟩
end Rigidity.Plane
