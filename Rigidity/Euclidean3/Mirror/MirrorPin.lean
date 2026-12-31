module

public import Rigidity.Euclidean3.Mirror.MirrorAlign

@[expose] public section

/-! A pinned flex of the deletion is determined on the active vertices
by a single rate. The argument applies to the aligned competitor as well. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r : Config n 4}

lemma span_q (s : Step G V v) (w : Witness G V v p q) {x : Point 4}
    (orth : ∀ i ∈ nbr G V v, z (q i) ⬝ᵥ x = 0) : x = 0 := by
  let t : Point 3 := fun k => x k.succ
  let c := -x 0 - q v ⬝ᵥ t
  have e (i) (hi : i ∈ nbr G V v) : (q i - q v) ⬝ᵥ t = c := by
    have a := orth i hi
    rw [z_dot] at a
    rw [sub_dotProduct]
    unfold c t
    linarith only [a]
  have zero : c = 0 := by
    by_contra nz
    apply no_constant_q s w
    refine ⟨c⁻¹ • t,funext fun i => ?_⟩
    change (q i - q v) ⬝ᵥ (c⁻¹ • t) = 1
    rw [dotProduct_smul,e i i.property,smul_eq_mul,inv_mul_cancel₀ nz]
  have tz := radial_span w.1 w.2.1 s.2.2.1.1 s.2.1.1 s.1 t (fun i hi => (e i hi).trans zero)
  change -x 0 - q v ⬝ᵥ t = 0 at zero
  rw [tz,dotProduct_zero,sub_zero,neg_eq_zero] at zero
  funext k
  cases k using Fin.cases with
  | zero => exact zero
  | succ j => exact congrFun tz j

lemma complete_zero (asub : A ⊆ V) (ws : W ⊆ V)
    (span : ∀ x, (∀ i ∈ W, y i ⬝ᵥ x = 0) → x = 0)
    (basis : ∀ x, (∀ i ∈ insert v A, y i ⬝ᵥ x = 0) → x = 0)
    (pin : Pinned A r) (all : ∀ i ∈ V, ∀ j ∈ V, sigma y r i j = 0) : Pinned V r := by
  have orth (j) (hj : j ∈ V) (i) (hi : i ∈ A) : y i ⬝ᵥ r j = 0 := by
    simpa [sigma,pin i hi] using all i (asub hi) j hj
  intro i hi
  by_contra nz
  have a : y v ⬝ᵥ r i ≠ 0 := by
    intro h
    exact nz (basis _ fun j hj => (mem_insert.mp hj).elim (fun e => e.symm ▸ h) (orth i hi j))
  apply nz
  apply span
  intro j hj
  let t := (y v ⬝ᵥ r j) / (y v ⬝ᵥ r i)
  have ratio : r j = t • r i := by
    apply sub_eq_zero.mp
    apply basis
    intro k hk
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases mem_insert.mp hk with rfl|m
    · rw [show t * (y _ ⬝ᵥ r i) = _ from div_mul_cancel₀ _ a,sub_self]
    rw [orth j (ws hj) k m,orth i hi k m,mul_zero,sub_zero]
  have z : y i ⬝ᵥ r i = 0 := by
    have h := all i hi i hi
    unfold sigma at h
    linarith
  simpa [sigma,ratio,dotProduct_smul,z] using all j (ws hj) i hi

def point (p : Config n 3) : Config n 4 := fun i => z (p i)
lemma point_eq (p : Config n 3) : point p = homogenize p 1 := by
  funext i
  change z (p i) = (1 : ℝ) • z (p i)
  rw [one_smul]

lemma one_motion (s : OneStep G V v) (hp : AlgebraicGeneric p)
    (he : Equivalent (restrict G V) 2 p q)
    (sub : A ⊆ V.erase v)
    (span : ∀ x, (∀ i ∈ nbr G V v, z (q i) ⬝ᵥ x = 0) → x = 0)
    (basis : ∀ x, (∀ i ∈ insert v A, z (q i) ⬝ᵥ x = 0) → x = 0)
    (m : Motion (restrict G (V.erase v)) (point q) r) (pin : Pinned A r)
    {i} (hi : i ∈ V.erase v) (nz : r i ≠ 0) :
    ∀ t, Motion (restrict G (V.erase v)) (point q) t → Pinned A t →
      ∃ c : ℝ, ∀ j ∈ V.erase v, t j = c • r j := by
  let H := V.erase v
  obtain ⟨B,h⟩ := one_rate s hp he (Subset.refl H)
  have coeff (x) (mx : Motion (restrict G H) (point q) x) :
      ∃ c : ℝ, ∀ i j : H, sigma (point q) x i j = c * B i j := by
    rw [point_eq] at mx
    obtain ⟨u,mu,rfl⟩ := motion_lift (a := 1) (fun _ => one_ne_zero) mx
    obtain ⟨c,hc⟩ := h u mu
    refine ⟨-c,fun i j => ?_⟩
    rw [point_eq,hom_sigma,hc]
    simp
  obtain ⟨c,hc⟩ := coeff r m
  have nc : c ≠ 0 := by
    intro z
    exact nz (complete_zero (y := point q) sub nbr_subset span basis pin (by
      intro j hj k hk
      simpa [z] using hc ⟨j,hj⟩ ⟨k,hk⟩) i hi)
  intro t mt pt
  obtain ⟨d,hd⟩ := coeff t mt
  have z : Pinned H (t - (d / c) • r) := by
    apply complete_zero (y := point q) sub nbr_subset span basis
    · intro j hj
      simp [pin _ hj,pt _ hj]
    intro j hj k hk
    have e : sigma (point q) (t - (d / c) • r) j k =
        sigma (point q) t j k - (d/c) * sigma (point q) r j k := by
      simp only [sigma,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul]
      ring
    rw [e,hc ⟨j,hj⟩ ⟨k,hk⟩,hd ⟨j,hj⟩ ⟨k,hk⟩,← mul_assoc,div_mul_cancel₀ _ nc,sub_self]
  exact ⟨d/c,fun j hj => sub_eq_zero.mp (z j hj)⟩

namespace Aligned
variable (h : Aligned G V v p q L A a)
include h
lemma lsub : L ⊆ nbr G V v := by rw [h.split]; exact subset_union_left
lemma asub : A ⊆ nbr G V v := by rw [h.split]; exact subset_union_right
lemma vout : v ∉ A := fun hv => (mem_erase.mp (nbr_subset (h.asub hv))).1 rfl
lemma basis_size : 4 ≤ (insert v A).card := by
  rw [card_insert_of_notMem h.vout]
  exact Nat.succ_le_succ h.large
lemma qbasis (x) (e : ∀ i ∈ insert v A, z (q i) ⬝ᵥ x = 0) : x = 0 := by
  apply z_span h.witness.1 h.basis_size
  intro i hi
  rw [← h.fix i hi]
  exact e i hi
end Aligned

end Rigidity.E3.Mirror
