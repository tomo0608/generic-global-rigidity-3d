module

public import Rigidity.Euclidean3.Mirror.MirrorPencil

@[expose] public section

/-! Stationarity for the Euclidean metric. The second derivation
keeps the first realization fixed. Applying it to the two moving
velocities places the second flex in the same two-plane. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r : Config n 4} {D E : Diff}

lemma span_two {U : Submodule ℝ (Point 4)} {x y : Point 4}
    (dim : Module.finrank ℝ U ≤ 2) (mx : x ∈ U) (my : y ∈ U)
    (nz : x ≠ 0) (out : y ∉ Submodule.span ℝ {x}) :
    U ≤ Submodule.span ℝ ({x,y} : Set (Point 4)) := by
  intro t m
  obtain ⟨k,h⟩ := codim_one _ _ ((Submodule.span_singleton_le_iff_mem _ _).mpr mx)
    (by rw [finrank_span_singleton nz]; exact dim) my out t m
  obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp h
  exact Submodule.mem_span_pair.mpr ⟨s,k,(sub_eq_iff_eq_add.mp e.symm).symm⟩

namespace Aligned
variable (h : Aligned G V v p q L A a) (d : Directions V A v a p q D E)
include h d

theorem stationary (jt : Source.jt44) (s : OneStep G V v) (hb : b ∈ L) (ne : a ≠ b) :
    ∀ x ∈ plane (speed D p) a b, diff D x ∈ plane (speed D p) a b := by
  obtain ⟨pen,norm⟩ := h.pencil d jt s hb ne
  let U := plane (speed D p) a b
  have ha := nbr_subset (h.lsub h.left)
  have ma : speed D p a ∈ U := pen.inside a pen.left
  have mb : speed D p b ∈ U := pen.inside b pen.right
  have wa : speed E q a ∈ U := by
    obtain ⟨t,e⟩ := h.normal _ hb
    have nz := h.deriv_ne d jt s hb ne e
    obtain ⟨c,hc⟩ := fixed_multiple s h.witness.1 (q := p) (fun _ _ _ => rfl)
      (h.asub.trans nbr_subset) (fun _ => z_span h.witness.1 (s.1.2.1.degree s.1.1))
      (fun _ => z_span h.witness.1 h.basis_size) (h.pmotion d) d.pin ha d.pnon d.pfix
    have eq := congrArg (diff E) (h.relation d hb e)
    rw [diff_sub,diff_smul,diff_smul,h.deriv_gap' d h.left,
      hc a ha,hc b (nbr_subset (h.lsub hb))] at eq
    have z := U.sub_mem (U.add_mem (U.smul_mem t (U.smul_mem c ma)) (U.smul_mem (E t) ma))
      (U.smul_mem c mb)
    rw [eq,sub_sub_cancel] at z
    have w := U.sub_mem z (U.smul_mem (E (D t)) norm)
    rw [add_sub_cancel_right] at w
    simpa [smul_smul,nz] using U.smul_mem (D t)⁻¹ w
  have no : speed E q a ∉ Submodule.span ℝ {gap p q a} := by
    intro mem
    obtain ⟨t,et⟩ := Submodule.mem_span_singleton.mp mem
    have nt : t ≠ 0 := fun z => d.qnon (by rw [← et,z,zero_smul])
    have eq := (h.qmotion d).1 a
    rw [← et,dotProduct_smul,smul_eq_mul] at eq
    have z := (mul_eq_zero.mp eq).resolve_left nt
    have e := gap_eval (p := p) (q := q) (q a) a
    rw [show point q a = _ from rfl] at z
    change Mirror.z (q a) ⬝ᵥ gap p q a = 0 at z
    rw [z,mul_zero,sq_zero,zero_sub] at e
    exact sq_ne (h.moved a h.left) (neg_eq_zero.mp e.symm)
  obtain ⟨k,hk⟩ := fixed_multiple s h.witness.1 h.witness.2.1 (h.asub.trans nbr_subset)
    (fun _ => span_q s.1 h.witness) h.qbasis (h.qmotion d) d.qpin ha d.qnon d.qfix
  intro x hx
  apply diff_mem D (U := U) norm wa _ _ (span_two (plane_bound _ _ _) norm wa
    (h.normal_nonzero h.left) no hx)
  · rw [h.deriv_gap d h.left]
    exact U.neg_mem ma
  rw [hk _ ha]
  exact U.smul_mem _ wa

end Aligned

def metric (x y : Point 4) := ∑ k : Fin 3, x k.succ * y k.succ

lemma metric_eval (D : Diff) (p : Config n 3) (i j) :
    speed D p i ⬝ᵥ diff D (point p j) = metric (speed D p i) (speed D p j) := by
  rw [speed_eq,dotProduct,Fin.sum_univ_succ]
  simp [diff,point,z,liftVel,metric,Derivation.map_one_eq_zero]

/-- The differentiated relations, with the normalizing equation
deferred until the rank-one direction is chosen. -/
structure MetricJet (G : Graph n) (V W : Finset (Fin n)) (y r : Config n 4)
    (a b : Fin n) (B : Point 4 → Point 4 → ℝ) (d : Config n 4) : Prop where
  vertex : ∀ i, y i ⬝ᵥ d i + B (r i) (r i) = 0
  edge : ∀ i ∈ V, ∀ j ∈ V, G.Adj i j →
    sigma y d i j + 2 * B (r i) (r j) = 0
  closed : ∀ i ∈ W, r i ≠ 0 → ∀ j ∈ ({a,b} : Finset (Fin n)),
    sigma y d i j + 2 * B (r i) (r j) = 0
  zero : ∀ i, r i = 0 → d i = 0
  inside : ∀ i, r i ∈ plane r a b → d i ∈ plane r a b

lemma metric_pair (D : Diff) (p : Config n 3) (i j)
    (fixed : sigma (point p) (speed D p) i j = 0) :
    sigma (point p) (dr D (speed D p)) i j + 2 * metric (speed D p i) (speed D p j) = 0 := by
  have e := congrArg D fixed
  rw [sigma,map_add,diff_dot,diff_dot,metric_eval,metric_eval,map_zero] at e
  have sym : metric (speed D p j) (speed D p i) = metric (speed D p i) (speed D p j) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [sym] at e
  unfold sigma dr
  linarith

theorem Aligned.metric_jet (h : Aligned G V v p q L A a) (d : Directions V A v a p q D E)
    (jt : Source.jt44) (s : OneStep G V v) (hb : b ∈ L) (ne : a ≠ b) :
    MetricJet G (V.erase v) (nbr G V v) (point p) (speed D p) a b metric (dr D (speed D p)) := by
  have pen := (h.pencil d jt s hb ne).1
  refine ⟨fun i => ?_,fun i hi j hj e => metric_pair D p i j (pen.motion.2 i j ⟨hi,hj,e⟩),
    fun i hi nz j hj => ?_,fun i zi => by simp [dr,zi],fun i mi => h.stationary d jt s hb ne _ mi⟩
  · have e := congrArg D (pen.motion.1 i)
    rw [diff_dot,metric_eval,map_zero] at e
    exact e
  have mi : i ∈ L := by
    rw [h.split] at hi
    exact (mem_union.mp hi).resolve_right fun t => nz (d.pin _ t)
  have mj : j ∈ L := (insert_subset h.left (singleton_subset_iff.mpr hb)) hj
  apply metric_pair
  have e := congrArg D (h.flat i mi j mj)
  rw [speed_rate,diff_sq,d.qfix i (nbr_subset (h.lsub mi)),d.qfix j (nbr_subset (h.lsub mj)),
    sub_self,dotProduct_zero,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

end Rigidity.E3.Mirror
