module

public import Rigidity.Euclidean3.FivePoints.FiveProofMixed

@[expose] public section

/-! Simultaneous vanishing at two external labels forces a trivial
motion. A quadric vanishing on a hyperplane and four generic points
off that hyperplane is zero. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {p : Config n 4}

lemma polar_sym (M : Mat4) (x y : Point 4) : x ⬝ᵥ polar M y = y ⬝ᵥ polar M x := by
  rw [polar_eval,polar_eval,add_comm]

lemma skew_plane (hp : AlgebraicGeneric p) {T Y : Finset (Fin n)} (tn : T.card = 3)
    (yn : Y.card = 4) (dis : Disjoint T Y) (M : Mat4)
    (van : ∀ a ∈ T, ∀ b ∈ T, p a ⬝ᵥ polar M (p b) = 0)
    (z : ∀ a ∈ Y, quadratic M (p a) = 0) : Mᵀ = -M := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Y.card by omega)
  have away (a) (h : a ∈ Y) : a ∉ T := disjoint_left.mp dis.symm h
  have size (a) (h : a ∈ Y) : (insert a T).card = 4 := by rw [card_insert_of_notMem (away a h),tn]
  let q : Config n 4 := fun a => if a = j then Pi.single 0 1 else 0
  obtain ⟨L,f⟩ := interpolation hp (size j hj)
  let d := L q 0
  have t (a) (ha : a ∈ T) : p a ⬝ᵥ d = 0 := by
    rw [dotProduct_comm]
    change (L q *ᵥ p a) 0 = _
    rw [← f q a (mem_insert_of_mem ha)]
    simp [q,show a ≠ j from fun e => away j hj (e ▸ ha)]
  have e : p j ⬝ᵥ d = 1 := by
    rw [dotProduct_comm]
    change (L q *ᵥ p j) 0 = _
    rw [← f q _ (mem_insert_self j T)]
    simp [q]
  have nz (a) (ha : a ∈ Y) : p a ⬝ᵥ d ≠ 0 := by
    intro zero
    have u : d = 0 := orthogonal_four hp (size a ha).ge _ (fun b hb =>
      (mem_insert.mp hb).elim (fun h => h.symm ▸ zero) (t b))
    rw [u,dotProduct_zero] at e
    exact zero_ne_one e
  let h := polar M (p j)
  have form (a) (ha : a ∈ T) : polar M (p a) = (p a ⬝ᵥ h) • d := by
    apply sub_eq_zero.mp
    apply orthogonal_four hp (size j hj).ge
    intro b hb
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases mem_insert.mp hb with rfl|k
    · rw [e,mul_one,polar_sym]; exact sub_self _
    rw [van b k a ha,t _ k,mul_zero,sub_self]
  have hjz : p j ⬝ᵥ h = 0 := by
    rw [show h = polar M (p j) from rfl,polar_eval,show p j ⬝ᵥ M *ᵥ p j = 0 from z j hj,add_zero]
  have decomp (x : Point 4) :
      polar M x = (x ⬝ᵥ h) • d + (x ⬝ᵥ d) • h := by
    apply sub_eq_zero.mp
    apply orthogonal_four hp (size j hj).ge
    intro b hb
    rw [dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,polar_sym]
    rcases mem_insert.mp hb with rfl|k
    · rw [e,hjz,mul_one,mul_zero,add_zero]; exact sub_self _
    rw [form b k,t b k,mul_zero,zero_add,dotProduct_smul,smul_eq_mul,mul_comm,sub_self]
  have hh : h = 0 := by
    apply orthogonal_four hp yn.ge
    intro a ha
    have k := polar_eval M (p a) (p a)
    rw [decomp,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      show p a ⬝ᵥ M *ᵥ p a = 0 from z a ha] at k
    exact (mul_eq_zero.mp (show (p a ⬝ᵥ h) * (p a ⬝ᵥ d) = 0 by linarith)).resolve_right (nz _ ha)
  apply skew_of_quadratic
  intro x
  have k := polar_eval M x x
  rw [decomp,hh,dotProduct_zero,zero_smul,smul_zero,add_zero,dotProduct_zero] at k
  unfold quadratic
  linarith

namespace Cluster
variable {G : Graph n} {S V U : Finset (Fin n)} {q : Config n 4}
  {i j w a b : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}
variable (c : Cluster G V S U p w L)
include c

lemma two_positions (jt : Source.jt44) (hi : i ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (ne : a ≠ b) (m : q ∈ kernelSpace G V S U p w L i)
    (z : atLabel G V U p w L i a q = 0) (y : atLabel G V U p w L i b q = 0) :
    q ∈ cliqueSpace ((V \ U).erase w) p := by
  have readyQ := (show q ∈ ready G V S U p w L i by rw [← c.kernel_ready jt hi]; exact m)
  apply c.skew_kernel jt hi readyQ
  intro j hj
  let Y := (nbr G V j).erase w
  let T := insert w ({a,b} : Finset (Fin n))
  have wa := (c.stars a ha).ne
  have wb := (c.stars b hb).ne
  have tn : T.card = 3 := by simp [T,wa,wb,ne]
  have ds : Disjoint T Y := by
    apply disjoint_left.mpr
    intro k hk g
    obtain ⟨d,t⟩ := mem_erase.mp g
    have u : k ∈ U := (insert_subset ha (singleton_subset_iff.mpr hb))
      ((mem_insert.mp hk).resolve_left d)
    exact disjoint_left.mp (c.noutside jt hj) t u
  have vanish (k) (hk : k ∈ T) : atLabel G V U p w L i k q = 0 := by
    simp only [T,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact m.2
    · exact z
    exact y
  apply skew_plane (c.stars i hi).hp tn (c.stars j hj).four ds
  · have aux (k) (hk : k ∈ T) (l) (hl : l ∈ T) (kw : k ≠ w) :
        p k ⬝ᵥ polar (L j q) (p l) = 0 := by
      rw [polar_eval]
      exact c.zeros_pair jt hi hj kw m (vanish k hk) (vanish l hl)
    intro k hk l hl
    by_cases e : k = w
    · by_cases f : l = w
      · rw [e,f,polar_eval,show p w ⬝ᵥ L j q *ᵥ p w = 0 from zero_quad readyQ hj,add_zero]
      rw [polar_sym]; exact aux _ hl _ hk f
    exact aux _ hk _ hl e
  intro k hk
  rw [quadratic,← (c.stars j hj).fit q k hk]
  exact (show Motion (restrict G ((V \ U).erase w)) p q from m.1.1).1 k

end Cluster
end Rigidity.E3.FiveProof
