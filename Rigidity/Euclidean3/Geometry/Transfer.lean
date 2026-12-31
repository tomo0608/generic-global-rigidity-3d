module

public import Rigidity.Euclidean3.Geometry.Derivations
public import Rigidity.Euclidean3.Stress.Hendrickson

@[expose] public section

/-! Generic squared-length fibers have a common space of equilibrium
stresses. A derivation on a field containing both realizations first gives
one inclusion of differential images. Maximal rank at p gives equality. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n}

lemma differentiate_sq {K : IntermediateField ℚ ℝ} (D : Differential K)
    (z : Fin n → Fin 3 → K) (i j : Fin n) :
    ((D.deriv (∑ k, (z i k - z j k)^2)).val : ℝ) =
      2 * vel (fun a b => (z a b).val) (fun a b => (D.deriv (z a b)).val) i j := by
  change (algebraMap K ℝ) (D.deriv _) = _
  rw [map_sum,map_sum,vel,dotProduct,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [sq, pow_two,Derivation.leibniz,smul_eq_mul,map_add,map_mul,map_sub,
    Pi.sub_apply,IntermediateField.algebraMap_apply]
  ring

lemma rational_lift (hp : AlgebraicGeneric p) (he : Equivalent G 2 p q)
    (w : Fin n × Fin 3 → ℚ) :
    rowMap G 2 p (fun i k => (w (i,k) : ℝ)) ∈ LinearMap.range (rowMap G 2 q) := by
  obtain ⟨K,D,hx,hy⟩ := extend_derivation hp w (flat q)
  choose x val dx using hx
  choose y vy using hy
  let a : Fin n → Fin 3 → K := fun i k => x (i,k)
  let b : Fin n → Fin 3 → K := fun i k => y (i,k)
  have p' : (fun i k => (a i k).val) = p := funext fun i => funext fun k => val (i,k)
  have q' : (fun i k => (b i k).val) = q := funext fun i => funext fun k => vy (i,k)
  have w' : (fun i k => (D.deriv (a i k)).val) = (fun i k => (w (i,k) : ℝ)) :=
    funext fun i => funext fun k => dx (i,k)
  refine ⟨fun i k => (D.deriv (b i k)).val,?_⟩
  funext e
  let i := e.val.1
  let j := e.val.2
  have eq : (∑ k, (a i k - a j k)^2) = ∑ k, (b i k - b j k)^2 := by
    apply (algebraMap K ℝ).injective
    simp only [map_sum,map_pow,map_sub,IntermediateField.algebraMap_apply]
    have h := he i j e.property.2
    rw [measure_sq,measure_sq,← p',← q'] at h
    exact h
  have rel := congrArg (fun r => (D.deriv r).val) eq
  rw [differentiate_sq,differentiate_sq,p',q',w'] at rel
  rw [eval_row,eval_row]
  exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) rel).symm

theorem differential_image (hp : AlgebraicGeneric p) (he : Equivalent G 2 p q) :
    LinearMap.range (rowMap G 2 p) = LinearMap.range (rowMap G 2 q) := by
  have inc : LinearMap.range (rowMap G 2 p) ≤ LinearMap.range (rowMap G 2 q) := by
    rintro _ ⟨u,rfl⟩
    let w (e : Fin n × Fin 3) : Fin n × Fin 3 → ℚ := fun f => if e = f then 1 else 0
    let z (e : Fin n × Fin 3) : Config n 3 := fun i k => (w e (i,k) : ℝ)
    have sum : ∑ e, flat u e • z e = u := by
      funext i k
      simp [Finset.sum_apply,z,w,flat,apply_ite,mul_ite]
    rw [← sum]
    rw [map_sum]
    simp_rw [map_smul]
    exact Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ (rational_lift hp he (w e)))
  exact Submodule.eq_of_le_of_finrank_eq inc
    (le_antisymm (Submodule.finrank_mono inc) (at_generic hp q G))


lemma work_at_vertex (s : Stress G V p M) (q : Config n 3) (a : Fin n) (k : Fin 3) :
    (∑ i, ∑ j, M i j * vel q (fun b => if b = a then Pi.single k 1 else 0) i j) =
      -2 * (M *ᵥ (fun i => q i k)) a := by
  let f (i j : Fin n) := if i = a then M i j * (q i k - q j k) else 0
  have eq (i j) : M i j * vel q (fun b => if b = a then Pi.single k 1 else 0) i j =
      f i j + f j i := by
    unfold vel f
    rw [dotProduct_sub,s.symm.apply j i]
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi,hj]
  have c : ∑ j, M a j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant a
  simp_rw [eq,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  have h : (∑ i, ∑ j, f i j) = -(M *ᵥ (fun i => q i k)) a := by
    simp only [f,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true,mul_sub,
      sum_sub_distrib,← sum_mul,c,zero_mul,zero_sub]
    rfl
  rw [h]; ring

theorem Stress.transfer (s : Stress G V p M) (hp : AlgebraicGeneric p)
    (he : Equivalent (restrict G V) 2 p q) : Stress G V q M := by
  refine ⟨s.symm,s.support,s.constant,?_⟩
  intro k
  funext a
  let u : Config n 3 := fun b => if b = a then Pi.single k 1 else 0
  have m : rowMap (restrict G V) 2 q u ∈ LinearMap.range (rowMap (restrict G V) 2 p) := by
    rw [differential_image hp he]
    exact ⟨u,rfl⟩
  obtain ⟨v,eq⟩ := m
  have same (i j) (adj : (restrict G V).Adj i j) (lt : i < j) :
      vel p v i j = vel q u i j := by
    let e : Edge (restrict G V) := ⟨(i,j),lt,adj⟩
    exact (eval_row e p v).symm.trans ((congrFun eq e).trans (eval_row e q u))
  have term (i j) : M i j * vel p v i j = M i j * vel q u i j := by
    by_cases z : M i j = 0
    · simp [z]
    obtain ⟨hi,hj,rfl | edge⟩ := s.support i j z
    · simp [vel]
    congr 1
    rcases lt_or_gt_of_ne edge.ne with lt | lt
    · exact same _ _ ⟨hi,hj,edge⟩ lt
    rw [vel_comm,vel_comm q]
    exact same _ _ ⟨hj,hi,edge.symm⟩ lt
  have h := s.virtual_work v
  simp_rw [term] at h
  unfold u at h
  rw [work_at_vertex s] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem competitor_affine (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (shared : ∀ x, SharedKernel G V p x → AffineValues V p x) (k : Fin 3) :
    AffineValues V p (fun i => q i k) :=
  shared _ (fun _ s => (s.transfer hp he).coordinate k)

end Rigidity.E3
