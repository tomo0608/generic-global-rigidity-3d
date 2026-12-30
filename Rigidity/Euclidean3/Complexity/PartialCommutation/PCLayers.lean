import Rigidity.Euclidean3.Complexity.PartialCommutation.PCLinearize
import Rigidity.Euclidean3.Complexity.PartialCommutation.PCRankLoop

/-! A nilpotent state system joins the first t+1 powers of an affine
matrix in a single rectangular pencil. -/
noncomputable section
open Finset Matrix
open scoped Classical Kronecker
namespace Rigidity.E3.PC
variable {σ ι β α : Type} {d : Fin 3 → ℕ} {J : Finset (Fin 3)}
    (A : System σ σ α) (t : ℕ) (start : β → σ) (V : Matrix σ ι ℚ)

def System.layerStep : System (Fin (t+1) × σ) (Fin (t+1) × σ) α where
  base := Matrix.of fun a b => if a.1.val + 1 = b.1.val then A.base a.2 b.2 else 0
  coeff k i := Matrix.of fun a b =>
    if a.1.val + 1 = b.1.val then A.coeff k i a.2 b.2 else 0

variable [Fintype α] (M : Point α d)

lemma System.layerStep_eval (p q : Fin (t+1)) (a b : σ) (u v : Block.TensorIndex d) :
    (A.layerStep t).eval M ((p,a),u) ((q,b),v) =
      if p.val + 1 = q.val then A.eval M (a,u) (b,v) else 0 := by
  by_cases h : p.val + 1 = q.val <;> simp [System.eval,layerStep,h]

variable [Fintype σ] [DecidableEq σ]

lemma System.layerStep_pow (j : ℕ) (p q : Fin (t+1)) (a b : σ) (u v : Block.TensorIndex d) :
    ((A.layerStep t).eval M ^ j) ((p,a),u) ((q,b),v) =
      if p.val + j = q.val then (A.eval M ^ j) (a,u) (b,v) else 0 := by
  induction j generalizing q b v with
  | zero =>
    by_cases h : p = q <;> simp [Matrix.one_apply,h,Fin.ext_iff.symm]
  | succ j ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply]
    simp only [Fintype.sum_prod_type,ih,layerStep_eval]
    by_cases h : p.val + (j+1) = q.val
    · let r : Fin (t+1) := ⟨p.val+j,by omega⟩
      rw [if_pos h,sum_eq_single r]
      · have hr : r.val + 1 = q.val := by dsimp [r]; omega
        simp [hr,show p.val + j = r.val from rfl, Matrix.mul_apply,Fintype.sum_prod_type]
      · intro i _ ne
        have hi : p.val + j ≠ i.val := fun eq => ne (Fin.ext eq.symm)
        simp [hi]
      · simp
    rw [if_neg h]
    apply sum_eq_zero
    intro i _
    by_cases hi : p.val + j = i.val
    · have hq : i.val + 1 ≠ q.val := by omega
      simp [hq]
    simp [hi]

lemma System.layerStep_nil :
    ((A.layerStep t).eval M ^ (t+1)) = 0 := by
  ext ⟨⟨p,a⟩,u⟩ ⟨⟨q,b⟩,v⟩
  rw [layerStep_pow,if_neg (by omega),zero_apply]

lemma System.layerStep_sum (q : Fin (t+1)) (a b : σ) (u v : Block.TensorIndex d) :
    (∑ j ∈ range (t+1), (A.layerStep t).eval M ^ j) ((0,a),u) ((q,b),v) =
      (A.eval M ^ q.val) (a,u) (b,v) := by
  simp [Matrix.sum_apply,layerStep_pow,q.isLt]

def layerStart : System β (Fin (t+1) × σ) α where
  base := Matrix.of fun a b => if (0,start a) = b then 1 else 0
  coeff _ _ := 0

def layerEnd : System (Fin (t+1) × σ) (Fin (t+1) × ι) α where
  base := Matrix.of fun a b => if a.1 = b.1 then V a.2 b.2 else 0
  coeff _ _ := 0

def layerZero : System β (Fin (t+1) × ι) α := ⟨0,fun _ _ => 0⟩

def System.layers : System ((Fin (t+1) × σ) ⊕ β) ((Fin (t+1) × σ) ⊕ (Fin (t+1) × ι)) α :=
  (A.layerStep t).realize (layerEnd t V) (layerStart t start) (layerZero t)

omit [Fintype σ] [Fintype α] in
theorem System.layers_supported (h : A.Supported J) :
    (A.layers t start V).Supported J := by
  intro k hk i
  ext (a|a) (b|b) <;>
    simp [layers,realize,layerStep,layerEnd,layerStart,layerZero,h k hk]

omit [Fintype σ] in
lemma layerStart_eval (a : β) (b : (Fin (t+1) × σ) × Block.TensorIndex d)
    (u : Block.TensorIndex d) :
    (layerStart t start).eval M (a,u) b = if ((0,start a),u) = b then 1 else 0 := by
  rcases b with ⟨i,v⟩
  by_cases h : u = v <;> simp [System.eval,layerStart,h]

omit [Fintype σ] [DecidableEq σ] in
lemma layerEnd_eval (p q : Fin (t+1)) (a : σ) (b : ι) (u v : Block.TensorIndex d) :
    (layerEnd t V).eval M ((p,a),u) ((q,b),v) =
      if p = q then (V ⊗ₖ unitTensor d) (a,u) (b,v) else 0 := by
  by_cases h : u = v <;> simp [System.eval,layerEnd,h,unitTensor,Matrix.one_apply]

omit [Fintype σ] [DecidableEq σ] in
lemma layerZero_eval : (layerZero (β := β) (ι := ι) t).eval M = 0 := by
  ext
  simp [layerZero,System.eval]

lemma layerStart_mul {ν : Type} (H : Matrix ((Fin (t+1) × σ) × Block.TensorIndex d) ν ℚ)
    (a : β) (u : Block.TensorIndex d) (b : ν) :
    ((layerStart t start).eval M * H) (a,u) b = H ((0,start a),u) b := by
  simp [Matrix.mul_apply,layerStart_eval,ite_mul]

def System.layerValues : Matrix (β × Block.TensorIndex d)
    ((Fin (t+1) × ι) × Block.TensorIndex d) ℚ :=
  Matrix.of fun r c => ((A.eval M)^c.1.1.val * (V ⊗ₖ unitTensor d)) (start r.1,r.2) (c.1.2,c.2)

omit [Fintype σ] [DecidableEq σ] in
lemma layerEnd_mul {ν : Type} [Fintype σ] (H : Matrix ν ((Fin (t+1) × σ) × Block.TensorIndex d) ℚ)
    (a : ν) (q : Fin (t+1)) (b : ι) (v : Block.TensorIndex d) :
    (H * (layerEnd t V).eval M) a ((q,b),v) =
      ∑ s, ∑ w, H a ((q,s),w) * (V ⊗ₖ unitTensor d) (s,w) (b,v) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,layerEnd_eval]
  rw [sum_eq_single q]
  · simp
  · intro p _ ne; simp [ne]
  · simp

theorem System.layerSeries :
    (layerZero (β := β) (ι := ι) t).eval M +
      (layerStart t start).eval M * (∑ j ∈ range (t+1), (A.layerStep t).eval M ^ j) *
        (layerEnd t V).eval M = A.layerValues t start V M := by
  rw [layerZero_eval,zero_add]
  ext ⟨a,u⟩ ⟨⟨q,b⟩,v⟩
  rw [layerEnd_mul]
  simp only [layerStart_mul,layerStep_sum,layerValues,Matrix.of_apply]
  simp only [Matrix.mul_apply,
    Fintype.sum_prod_type]

theorem System.layers_rank [Fintype ι] :
    ((A.layers t start V).eval M).rank = Fintype.card (Fin (t+1) × σ) * Block.volume d +
      (Matrix.of fun (r : β × Block.TensorIndex d)
         (c : (Fin (t+1) × ι) × Block.TensorIndex d) =>
        ((A.eval M)^c.1.1.val * (V ⊗ₖ unitTensor d)) (start r.1,r.2) (c.1.2,c.2)).rank := by
  rw [System.layers,System.realize_rank _ _ _ _ _ (A.layerStep_nil t M),A.layerSeries]
  rfl

def System.entryPencil (a b : σ) : System ((Fin (t+1) × σ) ⊕ Unit)
    ((Fin (t+1) × σ) ⊕ Unit) α :=
  (A.layers t (fun _ : Unit => a) (1 : Matrix σ σ ℚ)).select
    (Sum.map id id) (Sum.map id fun _ : Unit => (Fin.last t,b))

omit [Fintype σ] [Fintype α] in
theorem System.entryPencil_supported (a b : σ) (h : A.Supported J) :
    (A.entryPencil t a b).Supported J := by
  intro k hk i
  simp [entryPencil,System.select,A.layers_supported t _ _ h k hk i]
end Rigidity.E3.PC
