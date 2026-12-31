module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadPencilRank

@[expose] public section

/-! Rigidity of the simultaneous skew kernel. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof

lemma Minimal.full_trivial {n : ℕ} {G : Graph n} {p : Config n 4} (hp : AlgebraicGeneric p)
    {S V : Finset (Fin n)} {q : Config n 4} (c : Minimal G V S p)
    (m : Motion (restrict G V) p q) (tr : TrivialOn S p q) : TrivialOn V p q := by
  obtain ⟨r,mr,nt⟩ := c.toCounter.nontrivial hp
  obtain ⟨t,K,sk,f⟩ := c.unimotion hp mr nt m
  have z : t = 0 := by
    by_contra nz
    obtain ⟨M,h,g⟩ := tr
    apply nt
    refine ⟨t⁻¹ • (M - K),by rw [transpose_smul,transpose_sub,h,sk,neg_sub_neg,← neg_sub,smul_neg],?_⟩
    intro i hi
    have e := f _ (c.sub hi)
    rw [Pi.sub_apply,Pi.smul_apply,g i hi] at e
    rw [smul_mulVec,sub_mulVec,← e,sub_sub_cancel,inv_smul_smul₀ nz]
  rw [z,zero_smul,sub_zero] at f
  exact ⟨K,sk,f⟩

namespace Cluster
variable {n : ℕ} {F : Form n} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {i w : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}

lemma zero_quad (m : q ∈ ready F G V S U p w L i) {j} (hj : j ∈ U) :
    quadratic (L j q) (p w) = 0 := by
  rw [quadratic,agree m.1 j hj]
  exact m.2

variable (c : Cluster F G V S U p w L)
include c

lemma ready_extend (_hi : i ∈ U) (m : q ∈ ready F G V S U p w L i)
    (z : ∀ j ∈ U, quadratic (L j q) (p j) = 0) :
    ∃ r, Motion (restrict G V) p r ∧ (∀ j ∈ (V \ U).erase w, r j = q j) ∧
      (∀ j ∈ U, Fits (nbr G V j) p r (L j q)) := by
  let a := Function.update q w (L i q *ᵥ p w)
  have ma : Motion (restrict G (V \ U)) p a := by
    apply update_motion m.1.1.1 (L i q *ᵥ p w) m.2
    intro b hb
    rw [add_comm]
    exact edge m.1 ⟨b,hb⟩
  let r : Config n 4 := fun j => if j ∈ U then -((L j q)ᵀ *ᵥ p j) else a j
  have old (j) (hj : j ∈ (V \ U).erase w) : r j = q j := by
    simp [r,a,(mem_sdiff.mp (mem_erase.mp hj).2).2,(mem_erase.mp hj).1]
  have fit (j) (hj : j ∈ U) : Fits (nbr G V j) p r (L j q) := by
    intro k hk
    by_cases kw : k = w
    · subst k
      simp [r,a,(mem_sdiff.mp c.wmem).2,agree m.1 j hj]
    have k' := mem_erase.mpr ⟨kw,hk⟩
    rw [old _ (c.leaves hj k'),(c.stars j hj).fit q _ k']
  have fixed (j k) (hj : j ∈ U) (hk : k ∈ nbr G V j) : sigma p r j k = 0 := by
    have e : r j = -((L j q)ᵀ *ᵥ p j) := if_pos hj
    rw [sigma,e,fit j hj k hk,polar_flip,add_neg_cancel]
  refine ⟨r,⟨?_,?_⟩,old,fit⟩
  · intro j
    by_cases hj : j ∈ U
    · rw [show r j = -((L j q)ᵀ *ᵥ p j) from if_pos hj,polar_flip,neg_eq_zero]
      exact z _ hj
    rw [show r j = a j from if_neg hj]
    exact ma.1 j
  intro j k t
  by_cases hj : j ∈ U
  · exact fixed j k hj (mem_filter.mpr t.2)
  by_cases hk : k ∈ U
  · simpa only [sigma,add_comm] using fixed k j hk (mem_filter.mpr ⟨t.1,t.2.2.symm⟩)
  have h := ma.2 j k ⟨mem_sdiff.mpr ⟨t.1,hj⟩,mem_sdiff.mpr ⟨t.2.1,hk⟩,t.2.2⟩
  simpa only [sigma,r,if_neg hj,if_neg hk] using h

lemma skew_kernel (hi : i ∈ U) (m : q ∈ ready F G V S U p w L i)
    (sk : ∀ j ∈ U, (L j q)ᵀ = -L j q) : q ∈ cliqueSpace ((V \ U).erase w) p := by
  obtain ⟨r,mr,h,f⟩ := c.ready_extend hi m (fun j hj => skew_diag (sk j hj) _)
  have s := c.stars i hi
  have tr : TrivialOn S p r := by
    by_contra bad
    exact s.neighbour_nontrivial s.hp s.hv s.out mr bad (Subset.refl _) nbr_subset
      (by rw [s.degreeFive]; decide) ⟨L i q,sk i hi,f i hi⟩
  obtain ⟨K,u,g⟩ := s.full_trivial s.hp mr tr
  have vert : VertexMotion p q :=
    (show Motion (restrict G ((V \ U).erase w)) p q from m.1.1.1).1
  refine ⟨vert,fun j k e => ?_⟩
  have hv (l) (hl : l ∈ (V \ U).erase w) : q l = K *ᵥ p l := by
    rw [← h _ hl,g _ (mem_sdiff.mp (mem_erase.mp hl).2).1]
  rw [sigma,hv j e.1,hv k e.2.1]
  exact skew_pair u _ _

end Cluster
end Rigidity.E3.Bad
