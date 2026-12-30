import Mathlib.Tactic.IrreducibleDef
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCChain
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCWordCoeff

/-! Reduction of rank computation to nonvanishing tests of entries of powers.
The search lists the positive exponents in order, then the output and input
indices. In the absence of variables the scalar substitution suffices. -/
noncomputable section
open Finset Matrix
open scoped Classical Kronecker
namespace Rigidity.E3.PC

abbrev PowerTest := ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α],
  System ι ι α → ℕ → ι → ι → Input α

variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {d : Fin 3 → ℕ} {J : Finset (Fin 3)}

def System.PowerHit (S : System ι ι α) (t : ℕ) (a b : ι) (x : Input α) : Prop :=
  ∃ u v, (S.eval x.data ^ t) (a,u) (b,v) ≠ 0

instance System.decidablePowerHit (S : System ι ι α) (t : ℕ) (a b : ι) (x : Input α) :
    Decidable (S.PowerHit t a b x) := by
  unfold System.PowerHit
  infer_instance

def PowerTest.Solves (p : PowerTest) (J : Finset (Fin 3)) : Prop :=
  ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (S : System ι ι α) (t : ℕ) (a b : ι),
    S.Supported J → (∃ x, S.PowerHit t a b x) → S.PowerHit t a b (p S t a b)

section Ordered

variable {l m n : ℕ} (p : PowerTest) (T : System (Fin l ⊕ Fin m) (Fin l ⊕ Fin n) α)

abbrev System.PowerQuery := Fin (T.cutoff+1) × Fin m × Fin n

/-- Keep the large polynomial cutoff symbolic during kernel checking. -/
irreducible_def orderedQueries (l m n : ℕ) : List (Fin l × Fin m × Fin n) :=
  (List.finRange l).flatMap fun j =>
    (List.finRange m).flatMap fun a => (List.finRange n).map fun b => (j,a,b)

def System.powerQueries : List T.PowerQuery := orderedQueries (T.cutoff+1) m n

omit [Fintype α] in
theorem System.mem_powerQueries (q : T.PowerQuery) : q ∈ T.powerQueries := by
  rcases q with ⟨j,a,b⟩
  simp [powerQueries,orderedQueries_def]

omit [Fintype α] in
theorem System.powerQueries_length : T.powerQueries.length = (T.cutoff+1) * (m*n) := by
  simp [powerQueries,orderedQueries_def,List.length_flatMap,List.map_const']

def System.queryHit (q : T.PowerQuery) (x : Input α) : Prop :=
  T.square.PowerHit (q.1.val+1) (.inl q.2.1) (.inr (.inr q.2.2)) x

instance System.decidableQueryHit (q : T.PowerQuery) (x : Input α) :
    Decidable (T.queryHit q x) := by
  unfold System.queryHit
  infer_instance

theorem System.detects_iff_queryHit (x : Input α) :
    T.detects x.data ↔ ∃ q, T.queryHit q x := by
  rw [T.detects_iff_square]
  constructor
  · rintro ⟨j,h,a,b,u,v,nz⟩
    exact ⟨⟨⟨j,Nat.lt_succ_of_le h⟩,a,b⟩,u,v,nz⟩
  rintro ⟨⟨j,a,b⟩,u,v,nz⟩
  exact ⟨j.val,Nat.le_of_lt_succ j.isLt,a,b,u,v,nz⟩

def PowerTest.ask (q : T.PowerQuery) : Input α :=
  p T.square (q.1.val+1) (.inl q.2.1) (.inr (.inr q.2.2))

def firstGood {Q X : Type} (qs : List Q) (ask : Q → X)
    (check : Q → X → Prop) [∀ q x, Decidable (check q x)] (fallback : X) : X :=
  match qs.find? (fun q => decide (check q (ask q))) with
  | some q => ask q
  | none => fallback

theorem firstGood_spec {Q X : Type} (qs : List Q) (ask : Q → X)
    (check : Q → X → Prop) [∀ q x, Decidable (check q x)] (fallback : X)
    (q : Q) (mem : q ∈ qs) (good : check q (ask q)) :
    ∃ r, check r (firstGood qs ask check fallback) := by
  unfold firstGood
  cases e : qs.find? (fun q => decide (check q (ask q))) with
  | none => exact (List.find?_eq_none.mp e q mem (decide_eq_true good)).elim
  | some r =>
    have hr := List.find?_some e
    exact ⟨r,of_decide_eq_true hr⟩

def PowerTest.toTester : Tester := fun {β} [_] {_ _ _} T =>
  firstGood T.powerQueries (p.ask T) T.queryHit (zeroPoint β)

end Ordered
theorem System.eval_pow_empty (S : System ι ι α) (h : S.Supported ∅)
    (M : Point α d) (t : ℕ) :
    S.eval M ^ t = (S.base ^ t) ⊗ₖ unitTensor d := by
  have e : S.eval M = S.base ⊗ₖ unitTensor d := by
    have z (k : Fin 3) := h k (by simp)
    simp [System.eval_kron,z,Matrix.zero_kronecker]
  induction t with
  | zero => rw [pow_zero,pow_zero,unitTensor,Matrix.one_kronecker_one]
  | succ t ih =>
    rw [pow_succ,pow_succ,ih,e,← mul_kronecker_mul,unitTensor,Matrix.one_mul]

def PowerTest.empty : PowerTest := fun {_ α} [_] [_] [_] _ _ _ _ => zeroPoint α

theorem PowerTest.empty_solves : PowerTest.empty.Solves ∅ := by
  intro ι α _ _ _ S t a b h found
  obtain ⟨x,u,v,nz⟩ := found
  rw [S.eval_pow_empty h,Matrix.kronecker_apply] at nz
  have z : (S.base ^ t) a b ≠ 0 := left_ne_zero_of_mul nz
  change S.PowerHit t a b (zeroPoint α)
  let w : Block.TensorIndex (zeroPoint α).sizes := fun _ => (0 : Fin 1)
  refine ⟨w,w,?_⟩
  rw [S.eval_pow_empty h,Matrix.kronecker_apply,unitTensor,Matrix.one_apply_eq,mul_one]
  exact z

end Rigidity.E3.PC
