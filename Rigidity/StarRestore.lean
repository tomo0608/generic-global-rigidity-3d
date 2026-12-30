import Rigidity.StarExpand
open Function Finset Matrix
open scoped Classical
noncomputable section
namespace Rigidity.Star.Network
variable {n : ℕ} {E : Type} {N : Network n E} {v : Fin n} {c : E → Fin 3}

lemma open_surj [Fintype E] (N : Network n E) :
    IsOpen {g | Surjective (N.equation g)} := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  change Surjective (N.equation g) at hg
  choose u hu using hg
  let I := (1 : Matrix E E ℝ)
  let A := fun w => Matrix.of fun i => N.equation w (u (I i))
  have ct : Continuous (fun w => (A w).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [A,Matrix.of_apply,equation,LinearMap.coe_mk,AddHom.coe_mk,edgeRate]
    fun_prop
  refine ⟨{w | (A w).det ≠ 0},?_,isOpen_ne_fun ct continuous_const,?_⟩
  · intro w hw r
    obtain ⟨z,hz⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr
      ((A w).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hw)) r
    refine ⟨∑ i, z i • u (I i),?_⟩
    rw [map_sum]
    change z ᵥ* A w = r at hz
    rw [← hz,vecMul_eq_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  · have eq : A g = I := by ext i j; simp only [A,Matrix.of_apply,hu]
    change (A g).det ≠ 0
    rw [eq]
    simp [I]

lemma dense_basis (w : Fin 3 → Point 3) :
    Dense {y : Point 3 | (Matrix.of (fun i j => (1-y 0)*w i j +
      y 0 * (if i = j then 1 else 0))).det ≠ 0} := by
  let A := fun y : Point 3 => Matrix.of fun i j => (1-y 0)*w i j +
      y 0 * (if i = j then 1 else 0)
  have h : A (fun _ => 1) = 1 := by ext i j; simp [A,Matrix.one_apply]
  refine (dense_det A ?_ ⟨fun _ => 1,by rw [h,det_one]; exact one_ne_zero⟩).2
  intro y i j
  have p := (ContinuousLinearMap.proj 0 : Point 3 →L[ℝ] ℝ).analyticAt y
  exact ((analyticAt_const.sub p).mul analyticAt_const).add (p.mul analyticAt_const)

theorem restore [Fintype E] (hc : N.Colors c) (bal : N.Balanced v c)
    {g : N.Rest v ⊕ Double N v c → Point 3} (hs : Surjective ((contract hc v).equation g)) :
    ∃ q, Surjective (N.equation q) ∧ ∀ e : N.Rest v, q e.val = g (.inl e) := by
  let a := fun i => g (.inl i)
  let b := fun i : Double N v c => g (.inr i)
  let w := Function.extend Subtype.val b 0
  let F := fun (y : Point 3) (i j : Fin 3) =>
    (1-y 0)*w i j + y 0 * (if i = j then 1 else 0)
  let G := fun y => Sum.elim a (fun i : Double N v c => F y i.val)
  have ct : Continuous G := by
    apply continuous_pi
    rintro (i|i)
    · exact continuous_const
    · change Continuous (fun y => F y i.val)
      unfold F
      fun_prop
  have eq : G 0 = g := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      funext j
      change F 0 i.val j = _
      simp [F,w,Subtype.val_injective.extend_apply,b]
  have op := (open_surj (contract hc v)).preimage ct
  have hit : (0 : Point 3) ∈ G ⁻¹' {q | Surjective ((contract hc v).equation q)} := by
    rw [Set.mem_preimage,eq]
    exact hs
  obtain ⟨y,hy,hd⟩ := (dense_iff_inter_open.mp (dense_basis w)) _ op ⟨0,hit⟩
  exact expand hc bal a (F y) hd hy
end Rigidity.Star.Network
