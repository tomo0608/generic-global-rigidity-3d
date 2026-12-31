module

public import Rigidity.Definable

@[expose] public section

open Function Matrix Set
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {x : Config n d} {p : ℝ}

def Formula.orF {ι} (a b : Formula ι) : Formula ι := .neg (.conj (.neg a) (.neg b))
theorem Formula.eval_or {ι} (a b : Formula ι) (u : ι → ℝ) :
    (a.orF b).holds p u ↔ a.holds p u ∨ b.holds p u := by
  simp only [orF,holds]
  tauto

theorem weight_formula (hp : 1 < p) (i : Slot G d) :
    DefFn p (fun x => weights G p x i) := by
  intro ι ρ t
  let a : Term ι := .add (.var (ρ (src i.1) i.2)) (.neg (.var (ρ (dst i.1) i.2)))
  let e : Term (Option ι) := .exp (.var none)
  let q : Term (Option ι) := .exp (.mul (.var none) (.add .exponent (.neg (.rat 1))))
  refine ⟨Formula.orF (.conj (.eq a (.rat 0)) (.eq t (.rat 0)))
    (.ex (Formula.orF (.conj (.eq e a.lift) (.eq q t.lift))
        (.conj (.eq e (.neg a.lift)) (.eq (.neg q) t.lift)))), ?_⟩
  intro u
  let b := a.eval p u
  simp only [Formula.eval_or,Formula.holds,e,q,Term.eval_lift,Term.eval,Option.elim_none,
    Rat.cast_zero,Rat.cast_one,← sub_eq_add_neg]
  change (b = 0 ∧ t.eval p u = 0 ∨ ∃ r : ℝ,
      Real.exp r = b ∧ Real.exp (r*(p-1)) = t.eval p u ∨
      Real.exp r = -b ∧ -Real.exp (r*(p-1)) = t.eval p u) ↔ _
  have eq : diff (fun j k => u (ρ j k)) i = b := by simp [diff,b,a,Term.eval,sub_eq_add_neg]
  unfold weights
  rw [eq]
  constructor
  · rintro (⟨z,ht⟩|⟨r,⟨er,hr⟩|⟨er,hr⟩⟩)
    · simp [z,ht,Real.zero_rpow (sub_pos.mpr hp).ne']
    · have he : 0 < b := er ▸ Real.exp_pos r
      rw [if_neg (not_lt_of_ge he.le),one_mul,abs_of_pos he,Real.rpow_def_of_pos he,
        ← er,Real.log_exp,hr]
    · have he : 0 < -b := er ▸ Real.exp_pos r
      have hn := neg_pos.mp he
      rw [if_pos hn,neg_one_mul,abs_of_neg hn,Real.rpow_def_of_pos he,← er,Real.log_exp,hr]
  · intro ht
    rcases lt_trichotomy b 0 with neg|z|pos
    · right
      rw [if_pos neg,neg_one_mul,abs_of_neg neg,Real.rpow_def_of_pos (neg_pos.mpr neg)] at ht
      exact ⟨_,Or.inr ⟨Real.exp_log (neg_pos.mpr neg),ht⟩⟩
    · left
      exact ⟨z,by simpa [z,Real.zero_rpow (sub_pos.mpr hp).ne'] using ht.symm⟩
    · right
      rw [if_neg (not_lt_of_ge pos.le),one_mul,abs_of_pos pos,Real.rpow_def_of_pos pos] at ht
      exact ⟨_,Or.inl ⟨Real.exp_log pos,ht⟩⟩

open Four in
theorem def_row (hp : 1 < p) (e : Edge G) (i : Fin n × Fin d) :
    DefFn p (fun x => rowMatrix (weights G p x) e i) := by
  simp only [rowMatrix, Matrix.of_apply]
  apply DefFn.sub <;> split_ifs <;> first | exact weight_formula hp _ | exact DefFn.zero

open Four in
theorem generic_independent_nonint (hp : 1 < p) (hs : ∀ z : ℤ, p ≠ (z : ℝ))
    (hx : PGeneric p x) : IndependentAt G p x ↔ Forests G d := by
  refine ⟨necessary_forests, fun h => ?_⟩
  let A := fun y : Config n d => rowMatrix (weights G p y)
  have iff (y) : (A y * (A y)ᵀ).det ≠ 0 ↔ IndependentAt G p y :=
    (gram_surj (A y)).trans (row_surj _)
  apply (iff x).mp
  apply (DefFn.gram (A := A) (fun i j => def_row hp i j)).nonzero hx
  exact (dense_independent hs h).mono fun y hy => (iff y).mpr hy

open Four in
theorem generic_infRigid_nonint [Nonempty (Fin n)] (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hx : PGeneric p x) : InfRigid G p x ↔ Packs G d := by
  refine ⟨InfRigid.packs, fun h => ?_⟩
  let o : Fin n := Classical.arbitrary _
  let A := fun y : Config n d => (pinnedMatrix o (weights G p y))ᵀ
  have iff (y) : (A y * (A y)ᵀ).det ≠ 0 ↔ InfRigid G p y :=
    (gram_inj _).trans (pinned_iff o _)
  apply (iff x).mp
  apply (DefFn.gram (A := A) (p := p) ?_).nonzero hx
  · exact (dense_infRigid hs h).mono fun y hy => (iff y).mpr hy
  · intro i j
    cases j with
    | inl e => exact def_row hp e i
    | inr k =>
      simp only [A,Matrix.transpose_apply,pinnedMatrix,Matrix.of_apply,Sum.elim_inr]
      split_ifs <;> first | exact DefFn.one | exact DefFn.zero

theorem PGeneric.strict (hx : PGeneric p x) (i : Slot G d) : diff x i ≠ 0 :=
  sub_ne_zero.mpr (fun h => i.1.property.1.ne (hx.coord i.2 h))

theorem generic_local_of_packs [Nonempty (Fin n)] (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hx : PGeneric p x) (ht : Packs G d) :
    Local G p x :=
  ((generic_infRigid_nonint hp hs hx).mpr ht).localRigidity hp hx.strict (Classical.arbitrary _)

end Rigidity
