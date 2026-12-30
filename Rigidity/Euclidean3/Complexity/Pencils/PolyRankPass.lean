import Rigidity.Euclidean3.Complexity.Programs.PolyAxisPass
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open Function

theorem cutTriple_idem (a : ℕ) (d : TensorDims) (M : Triple) :
    cutTriple a d (cutTriple a d M) = cutTriple a d M := by
  funext k l i j
  simp only [cutTriple,cutTables]
  split <;> rfl

theorem tablePoint_cut (a : ℕ) (d : TensorDims) (M : Triple) :
    tablePoint a d (cutTriple a d M) = tablePoint a d M := by
  funext k l
  ext i j
  simp [tablePoint,toMatrix,cutTriple,cutTables,l.isLt,i.isLt,j.isLt]

theorem tensorScore_cut (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) :
    tensorScore r c a d B A (cutTriple a d M) = tensorScore r c a d B A M := by
  rw [tensorScore_tablePoint,tablePoint_cut,← tensorScore_tablePoint]

theorem tensorScore_le (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) :
    tensorScore r c a d B A M ≤ c * tensorSize d := by
  rw [tensorScore,elimRank_table,unary_length]
  simpa using (toMatrix (r * tensorSize d) (c * tensorSize d) (tensorTable d a B A M)).rank_le_card_width

/-- Freeze a substitution as soon as one full pass preserves the rank. -/
def keepPass (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : Triple :=
  let N := axisPass r c a d B A M
  if tensorScore r c a d B A M = tensorScore r c a d B A N then M else N

def rankPass (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : Triple :=
  cutTriple a d (keepPass r c a d B A (cutTriple a d M))

def firstPass (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : Triple :=
  cutTriple a d (axisPass r c a d B A M)

def roundTriple (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : Triple :=
  (rankPass r c a d B A)^[c * tensorSize d] (firstPass r c a d B A M)

variable {a : ℕ} {d : TensorDims} {B : Table} {A M : Triple}

theorem rankPass_spec (pos : ∀ k, 0 < d k)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j)) (cut : cutTriple a d M = M) :
    tensorScore r c a d B A M < tensorScore r c a d B A (rankPass r c a d B A M) ∨
    (rankPass r c a d B A M = M ∧ tensorSize d ∣ tensorScore r c a d B A M) := by
  rw [rankPass,cut]
  rcases axisPass_spec (r := r) (c := c) (a := a) (B := B) (A := A) (M := M) pos cop with h|⟨e,g⟩
  · left
    simpa only [tensorScore_cut,keepPass,if_neg h.ne] using h
  right
  exact ⟨by simp only [keepPass,if_pos e,cut],g⟩

theorem rankPass_iter (pos : ∀ k, 0 < d k)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j)) (cut : cutTriple a d M = M) (n : ℕ)
    (fuel : c * tensorSize d ≤ tensorScore r c a d B A M + n) :
    let N := (rankPass r c a d B A)^[n] M
    tensorScore r c a d B A M ≤ tensorScore r c a d B A N ∧
      tensorSize d ∣ tensorScore r c a d B A N := by
  induction n generalizing M with
  | zero =>
    rcases rankPass_spec (r := r) (c := c) (B := B) (A := A) pos cop cut with h|h
    · exact False.elim ((not_lt.mpr (Nat.le_trans (tensorScore_le _ _ _ _ _ _ _) fuel)) h)
    exact ⟨le_rfl,h.2⟩
  | succ n ih =>
    dsimp only
    rcases rankPass_spec (r := r) (c := c) (B := B) (A := A) pos cop cut with h|⟨e,g⟩
    · rw [iterate_succ_apply]
      have t := ih (M := rankPass r c a d B A M) (cutTriple_idem _ _ _) (by omega)
      exact ⟨h.le.trans t.1,t.2⟩
    rw [iterate_fixed e]
    exact ⟨le_rfl,g⟩


theorem roundTriple_spec (pos : ∀ k, 0 < d k)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j)) :
    tensorScore r c a d B A M ≤ tensorScore r c a d B A (roundTriple r c a d B A M) ∧
    tensorSize d ∣ tensorScore r c a d B A (roundTriple r c a d B A M) := by
  have h := rankPass_iter (r := r) (c := c) (B := B) (A := A) (M := firstPass r c a d B A M)
    pos cop (cutTriple_idem _ _ _) (c * tensorSize d) (Nat.le_add_left _ _)
  refine ⟨le_trans ?_ h.1,h.2⟩
  rw [firstPass,tensorScore_cut]
  rcases axisPass_spec (r := r) (c := c) (a := a) (B := B) (A := A) (M := M) pos cop with h|h
  · exact h.le
  exact h.1.le

theorem roundTriple_gain (pos : ∀ k, 0 < d k)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j)) {s : ℕ}
    (h : s * tensorSize d < tensorScore r c a d B A M) :
    (s+1) * tensorSize d ≤ tensorScore r c a d B A (roundTriple r c a d B A M) := by
  obtain ⟨le,t,eq⟩ := roundTriple_spec (r := r) (c := c) (a := a) (B := B)
    (A := A) (M := M) pos cop
  rw [eq,mul_comm (tensorSize d) t] at le ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right (h.trans_le le))

def SmallTriple (w : ℕ) (M : Triple) :=
  ∀ k l i j, ∃ z : ℕ, z ≤ w ∧ M k l i j = z

theorem SmallTriple.cut {w : ℕ} (h : SmallTriple w M) (a : ℕ) (d : TensorDims) :
    SmallTriple w (cutTriple a d M) := by
  intro k l i j
  rw [cutTriple,cutTables]
  split
  · exact h k l i j
  exact ⟨0,Nat.zero_le _,by simp⟩

theorem iterPass_data (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) (n : ℕ) :
    let N := (rankPass r c a d B A)^[n] (firstPass r c a d B A M)
    cutTriple a d N = N ∧ SmallTriple (c * tensorSize d) N := by
  induction n with
  | zero => exact ⟨cutTriple_idem _ _ _,SmallTriple.cut axisPass_bound _ _⟩
  | succ n ih =>
    dsimp only
    rw [iterate_succ_apply',rankPass,ih.1]
    refine ⟨cutTriple_idem _ _ _,SmallTriple.cut ?_ _ _⟩
    unfold keepPass
    dsimp only
    split
    · exact ih.2
    exact axisPass_bound

theorem roundTriple_bound (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) :
    SmallTriple (c * tensorSize d) (roundTriple r c a d B A M) :=
  (iterPass_data r c a d B A M (c*tensorSize d)).2

end Rigidity.E3.Poly
