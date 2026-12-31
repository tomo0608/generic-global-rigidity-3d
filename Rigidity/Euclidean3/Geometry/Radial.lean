module

public import Rigidity.Euclidean3.Elimination.RigidDeletion

@[expose] public section

/-! At any realization equivalent to a generic rigid one, the vectors from
each vertex to its neighbours span three-space. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3} {v : Fin n}

lemma rank_via_ker {A B C : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {f : A →ₗ[ℝ] B} {g : A →ₗ[ℝ] C} (e : LinearMap.ker f ≤ LinearMap.ker g) :
    Module.finrank ℝ (LinearMap.range g) ≤ Module.finrank ℝ (LinearMap.range f) := by
  have l := Submodule.finrank_mono e
  have a := f.finrank_range_add_finrank_ker
  have b := g.finrank_range_add_finrank_ker
  omega

lemma flat_bound {z : Point 3} (nz : z ≠ 0) (hv : v ∈ V)
    (flat : ∀ i ∈ V, (q i - q v) ⬝ᵥ z = 0) :
    rowRank (restrict G V) 2 q ≤ (V.card - 1) * 2 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nz
  change z k ≠ 0 at hk
  let J := (univ : Finset (Fin 3)).erase k
  let f : Config n 3 →ₗ[ℝ] (V.erase v → J → ℝ) := {
    toFun u i j := z k * (u i j - u v j) - z j * (u i k - u v k)
    map_add' := by intros; ext; simp; ring
    map_smul' := by intros; ext; simp; ring }
  have sub : LinearMap.ker f ≤ LinearMap.ker (rowMap (restrict G V) 2 q) := by
    intro u hu
    have a : f u = 0 := hu
    have eq (i) (m : i ∈ V) : u i - u v = ((u i k - u v k) / z k) • z := by
      funext j
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      field_simp
      by_cases iv : i = v
      · subst i; ring
      by_cases jk : j = k
      · subst j; ring
      have b : z k * (u i j - u v j) - z j * (u i k - u v k) = 0 :=
        congrFun (congrFun a ⟨i,mem_erase.mpr ⟨iv,m⟩⟩) ⟨j,mem_erase.mpr ⟨jk,mem_univ _⟩⟩
      linarith
    rw [LinearMap.mem_ker]
    funext e
    let i := e.val.1
    let j := e.val.2
    have hi : i ∈ V := e.property.2.1
    have hj : j ∈ V := e.property.2.2.1
    rw [eval_row]
    change (q i - q j) ⬝ᵥ (u i - u j) = 0
    have c : (q i - q j) ⬝ᵥ z = 0 := by
      rw [← sub_sub_sub_cancel_right (q i) (q j) (q v),sub_dotProduct,flat _ hi,flat _ hj,sub_self]
    rw [← sub_sub_sub_cancel_right (u i) (u j) (u v),eq _ hi,eq _ hj,dotProduct_sub,
      dotProduct_smul,dotProduct_smul,c,smul_zero,smul_zero,sub_self]
  refine (rank_via_ker sub).trans ((Submodule.finrank_le _).trans ?_)
  simp [Module.finrank_pi_fintype,J,card_erase_of_mem hv,card_erase_of_mem (mem_univ k)]

theorem radial_span (hp : AlgebraicGeneric p) (he : Equivalent (restrict G V) 2 p q)
    (rig : Rigid G V) (size : 5 ≤ V.card) (hv : v ∈ V) (z : Point 3)
    (orth : ∀ i ∈ nbr G V v, (q i - q v) ⬝ᵥ z = 0) : z = 0 := by
  let u : Config n 3 := fun i => if i = v then z else 0
  have fixed : FixedAt G V q u := by
    intro i hi j hj a
    by_cases iv : i = v
    · subst i
      rw [vel,show u v = z by simp [u],show u j = 0 by simp [u,a.ne.symm],sub_zero,
        ← neg_sub (q j),neg_dotProduct,orth j (mem_filter.mpr ⟨hj,a⟩),neg_zero]
    by_cases jv : j = v
    · subst j
      simp [vel,u,iv,orth i (mem_filter.mpr ⟨hi,a.symm⟩)]
    simp [vel,u,iv,jv]
  by_contra nz
  have flat (i) (hi : i ∈ V) : (q i - q v) ⬝ᵥ z = 0 := by
    by_cases a : i = v
    · simp [a]
    have m := rig.fixed size (Subset.refl _) (by omega) hp he fixed hi hv
    simp [vel,u,a] at m
    rw [sub_dotProduct]; linarith
  have k := flat_bound (G := G) nz hv flat
  have l := rig.2
  rw [rank_at_generic hp,rowRank,differential_image hp he] at l
  unfold rowRank at k
  omega

end Rigidity.E3
