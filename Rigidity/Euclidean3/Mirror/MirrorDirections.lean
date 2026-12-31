module

public import Rigidity.Euclidean3.Mirror.MirrorFlex

@[expose] public section

/-! Two derivations through the aligned realization. Each holds one
deletion fixed and gives a nonzero pinned flex at the other deletion.
This avoids making a second genericity assumption on the competitor. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W A L : Finset (Fin n)} {v a b : Fin n}
  {p q : Config n 3} {y r : Config n 4}

def speed (D : Diff) (p : Config n 3) : Config n 4 := fun i => diff D (u (p i))

lemma speed_eq (D : Diff) (p : Config n 3) :
    speed D p = liftVel p (fun i => diff D (p i)) 1 := by
  funext i k
  simp only [speed,liftVel,Pi.one_apply,one_smul,diff,u]
  cases k using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,Fin.cons_zero]
    have e := congrArg D (show (-(p i ⬝ᵥ p i)/2)*2 = -(p i ⬝ᵥ p i) by ring)
    rw [Derivation.leibniz,show D 2 = 0 by
      rw [show (2:ℝ) = 1+1 by norm_num,map_add,Derivation.map_one_eq_zero,zero_add],
      map_neg,diff_dot,smul_eq_mul,smul_eq_mul] at e
    unfold diff at e ⊢
    linarith only [e]
  | succ j => simp [diff]

lemma speed_zero (D : Diff) (p : Config n 3) (i) :
    speed D p i = 0 ↔ diff D (p i) = 0 := by
  rw [speed_eq]
  constructor
  · intro h
    funext k
    simpa [liftVel] using congrFun h k.succ
  intro h
  ext j
  cases j using Fin.cases <;> simp [liftVel,h]

lemma speed_rate (D : Diff) (p : Config n 3) (i j) :
    D (sq (p i) (p j)) = -2 * sigma (point p) (speed D p) i j := by
  rw [diff_sq,point_eq,speed_eq,hom_sigma,vel]
  simp
  ring

lemma speed_motion (D : Diff) (p : Config n 3)
    (h : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → D (sq (p i) (p j)) = 0) :
    Motion (restrict G W) (point p) (speed D p) := by
  rw [speed_eq,point_eq]
  apply lift_motion
  intro i hi j hj e
  have m := h i hi j hj e
  rw [diff_sq] at m
  exact (mul_eq_zero.mp m).resolve_left (by norm_num)

structure Directions (V A : Finset (Fin n)) (v a : Fin n) (p q : Config n 3)
    (D E : Diff) : Prop where
  pfix : ∀ i ∈ V.erase v, diff E (p i) = 0
  qfix : ∀ i ∈ V.erase v, diff D (q i) = 0
  pnon : speed D p a ≠ 0
  qnon : speed E q a ≠ 0
  pin : Pinned A (speed D p)
  qpin : Pinned A (speed E q)

namespace Aligned
variable (h : Aligned G V v p q L A a)
include h

lemma vary_v (hv : v ∈ V) :
    ∃ E : Diff, (∀ i ∈ V.erase v, diff E (p i) = 0) ∧ speed E q a ≠ 0 := by
  obtain ⟨E,e⟩ := prescribe h.witness.1 (fun i => if i = v then q a - p a else 0)
  have av := (mem_erase.mp (nbr_subset (h.lsub h.left))).1
  refine ⟨E,fun i hi => by rw [e,if_neg (mem_erase.mp hi).1],fun zero => ?_⟩
  have eq : sq (p v) (p a) = sq (q v) (q a) :=
    h.witness.2.1 _ _ ⟨hv,mem_filter.mp (h.lsub h.left)⟩
  have de := congrArg E eq
  rw [h.fix v (mem_insert_self _ _),diff_sq,diff_sq,e,e,if_pos rfl,if_neg av,
    (speed_zero _ _ _).mp zero,sub_zero] at de
  apply sq_ne (h.moved a h.left)
  rw [show sq (q a) (p a) = (q a - p a) ⬝ᵥ (q a - p a) by simp [sq,measure_sq,dotProduct,pow_two]]
  simp only [sub_dotProduct] at de ⊢
  linarith

lemma move_q (D : Diff) (d : ∀ i ∈ V.erase v, ∀ j ∈ V.erase v, G.Adj i j →
    D (sq (p i) (p j)) = 0) :
    Motion (restrict G (V.erase v)) (point q) (speed D q) := by
  apply speed_motion
  intro i hi j hj e
  rw [← show sq (p i) (p j) = sq (q i) (q j) from h.witness.2.1 _ _
    ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,e⟩]
  exact d i hi j hj e

lemma directions (s : OneStep G V v) : ∃ D E, Directions V A v a p q D E := by
  obtain ⟨E,fix,qe⟩ := h.vary_v s.1.1
  obtain ⟨r,m,pin,nz⟩ := h.pinned_flex s.1
  rw [point_eq] at m
  obtain ⟨x,mx,rfl⟩ := motion_lift (a := 1) (fun _ => one_ne_zero) m
  obtain ⟨T,d⟩ := prescribe h.witness.1 x
  have same : speed T p = liftVel p x 1 := by rw [speed_eq,show (fun i => diff T (p i)) = x from funext d]
  have et : Motion (restrict G (V.erase v)) (point q) (speed E q) :=
    h.move_q E (by intro i hi j hj _; rw [diff_sq,fix i hi,fix j hj,sub_self,dotProduct_zero,mul_zero])
  have tt : Motion (restrict G (V.erase v)) (point q) (speed T q) :=
    h.move_q T (by intro i hi j hj e; rw [diff_sq,d i,d j,← vel,mx i hi j hj e,mul_zero])
  have ep : Pinned A (speed E q) := by
    intro i hi
    rw [speed_zero,h.fix i (mem_insert_of_mem hi),fix i (nbr_subset (h.asub hi))]
  have tp : Pinned A (speed T q) := by
    intro i hi
    rw [speed_zero,h.fix i (mem_insert_of_mem hi),← speed_zero,same,pin i hi]
  obtain ⟨c,hc⟩ := one_motion s h.witness.1 h.witness.2.1 (h.asub.trans nbr_subset)
    (fun _ => span_q s.1 h.witness) h.qbasis et ep (nbr_subset (h.lsub h.left)) qe _ tt tp
  let D : Diff := T - c • E
  have eq (z : Config n 3) (i) : speed D z i = speed T z i - c • speed E z i := by
    ext; rfl
  have ps (i) (hi : i ∈ V.erase v) : speed D p i = liftVel p x 1 i := by
    rw [eq,same,(speed_zero _ _ _).mpr (fix i hi),smul_zero,sub_zero]
  refine ⟨D,E,fix,fun i hi => ?_,by rw [ps a (nbr_subset (h.lsub h.left))]; exact nz,qe,
    fun i hi => (ps i (nbr_subset (h.asub hi))).trans (pin i hi),ep⟩
  rw [← speed_zero,eq,hc i hi,sub_self]

end Aligned
end Rigidity.E3.Mirror
