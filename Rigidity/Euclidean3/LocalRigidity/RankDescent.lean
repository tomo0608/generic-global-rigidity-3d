import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank
import Mathlib.Algebra.Algebra.Rat

/-! Deterministic descent of an affine matrix pencil to small integers.
Each coordinate is replaced in the supplied order. The search tests the
integers from zero through the column count, retaining the first maximizer
and its score. The outer loop carries both the mixed assignment and the
integers chosen so far. -/
open Finset Matrix MvPolynomial
namespace Rigidity.E3.PC
variable {K E ι κ α : Type}

/-- One initial score and one new score in each recursive step. -/
def bestThrough (score : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,score 0)
  | n+1 =>
    let prev := bestThrough score n
    let next := score (n+1)
    if prev.2 < next then (n+1,next) else prev

lemma bestThrough_spec (score : ℕ → ℕ) (n : ℕ) :
    (bestThrough score n).1 ≤ n ∧ (bestThrough score n).2 = score (bestThrough score n).1 ∧
      ∀ j ≤ n, score j ≤ (bestThrough score n).2 := by
  induction n with
  | zero => simp [bestThrough]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [bestThrough]
    split
    · refine ⟨le_rfl,rfl,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact le_rfl
      exact (c j (Nat.le_of_lt_succ lt)).trans (by omega)
    refine ⟨a.trans (Nat.le_succ _),b,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · omega
    exact c j (Nat.le_of_lt_succ lt)

section Search
variable [DecidableEq α] [NatCast K]

/-- A rank oracle on coefficient vectors suffices for the coordinate search. -/
def replaceCoordinate (test : (α → K) → ℕ) (n : ℕ)
    (s : (α → K) × (α → ℕ)) (i : α) : (α → K) × (α → ℕ) :=
  let m := (bestThrough (fun j => test (Function.update s.1 i (j : K))) n).1
  (Function.update s.1 i (m : K),Function.update s.2 i m)

def sweep (test : (α → K) → ℕ) (n : ℕ) (x : α → K) (l : List α) :
    (α → K) × (α → ℕ) :=
  l.foldl (replaceCoordinate test n) (x,fun _ => 0)

end Search

section BaseChange
variable [Field K] [Field E] [Fintype ι] [Fintype κ]

theorem rank_map (f : K →+* E) (A : Matrix ι κ K) : (A.map f).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨r,c,h⟩ := rank_minor (A.map f)
    apply minor_le_rank A (r := r) (c := c)
    intro z
    apply h
    rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det,z,map_zero]
  obtain ⟨r,c,h⟩ := rank_minor A
  apply minor_le_rank _ (r := r) (c := c)
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact fun e => h (f.injective (e.trans (map_zero _).symm))

theorem rank_rat_map (K : Type) [Field K] [CharZero K] (A : Matrix ι κ ℚ) :
    (A.map (algebraMap ℚ K)).rank = A.rank := rank_map _ _

end BaseChange

section Pencil
variable [Field K] [CharZero K] [Fintype ι] [Fintype κ]

/-- Specialization of a single scalar in an affine pencil. -/
theorem line_candidate (U V : Matrix ι κ K) (a : K) :
    ∃ m : ℕ, m ≤ Fintype.card κ ∧ (U + a • V).rank ≤ (U + (m : K) • V).rank := by
  let P : Matrix ι κ (MvPolynomial Unit K) := .of fun i j => C (U i j) + X () * C (V i j)
  have deg (i j) : (P i j).totalDegree ≤ 1 := by
    unfold P
    rw [of_apply]
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
    · simp
    simp
  obtain ⟨x,hx,h⟩ := rank_grid_le P (fun _ => a) 1 deg
  have initial : P.map (aeval (fun _ => a)) = U + a • V := by
    ext i j
    simp [P]
  have final : P.map (eval (fun i => (x i : K))) = U + (x () : K) • V := by
    ext i j
    simp [P]
  rw [initial,final] at h
  exact ⟨x (),by simpa using hx (),h⟩

variable [Fintype α]

def affine (K : Type) [Field K] [CharZero K] (B : Matrix ι κ ℚ)
    (A : α → Matrix ι κ ℚ) (x : α → K) : Matrix ι κ K :=
  B.map (algebraMap ℚ K) + ∑ i, x i • (A i).map (algebraMap ℚ K)

omit [Fintype ι] [Fintype κ] in
lemma affine_map (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ) (y : α → ℕ) :
    (affine ℚ B A (fun i => (y i : ℚ))).map (algebraMap ℚ K) =
      affine K B A (fun i => (y i : K)) := by
  ext i j
  simp [affine,Matrix.sum_apply,map_sum]

theorem coordinate_candidate [DecidableEq α] (B : Matrix ι κ ℚ)
    (A : α → Matrix ι κ ℚ) (x : α → K) (i : α) :
    ∃ m : ℕ, m ≤ Fintype.card κ ∧
      (affine K B A x).rank ≤ (affine K B A (Function.update x i (m : K))).rank := by
  let V := fun j => (A j).map (algebraMap ℚ K)
  let U := B.map (algebraMap ℚ K) + ∑ j ∈ univ.erase i, x j • V j
  have eq (y : K) : affine K B A (Function.update x i y) = U + y • V i := by
    change B.map (algebraMap ℚ K) + ∑ j, Function.update x i y j • V j = _
    rw [← sum_erase_add _ _ (mem_univ i),Function.update_self,← add_assoc]
    have aux : (∑ j ∈ univ.erase i, Function.update x i y j • V j) =
        ∑ j ∈ univ.erase i, x j • V j := by
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [aux]
  obtain ⟨m,small,e⟩ := line_candidate U (V i) (x i)
  rw [← eq,← eq,Function.update_eq_self] at e
  exact ⟨m,small,e⟩

end Pencil

section Sweep
variable [DecidableEq α] [NatCast K]

lemma replace_spec (test : (α → K) → ℕ) (n : ℕ)
    (ok : ∀ x i, ∃ m : ℕ, m ≤ n ∧ test x ≤ test (Function.update x i (m : K)))
    (s : (α → K) × (α → ℕ)) (i : α) :
    test s.1 ≤ test (replaceCoordinate test n s i).1 ∧
      ∃ m : ℕ, m ≤ n ∧ replaceCoordinate test n s i =
        (Function.update s.1 i (m : K),Function.update s.2 i m) := by
  let score (j : ℕ) := test (Function.update s.1 i (j : K))
  obtain ⟨m,small,e⟩ := ok s.1 i
  obtain ⟨b,h,r⟩ := bestThrough_spec score n
  exact ⟨e.trans ((r _ small).trans h.le),_,b,rfl⟩

theorem sweep_spec (test : (α → K) → ℕ) (n : ℕ)
    (ok : ∀ x i, ∃ m : ℕ, m ≤ n ∧ test x ≤ test (Function.update x i (m : K)))
    (x : α → K) (l : List α) :
    test x ≤ test (sweep test n x l).1 ∧
      ∀ i ∈ l, (sweep test n x l).2 i ≤ n ∧
        (sweep test n x l).1 i = ((sweep test n x l).2 i : K) := by
  induction l using List.reverseRecOn with
  | nil => simp [sweep]
  | append_singleton l i ih =>
    have append : sweep test n x (l ++ [i]) =
        replaceCoordinate test n (sweep test n x l) i := by
      simp [sweep,List.foldl_append]
    rw [append]
    obtain ⟨a,m,b,e⟩ := replace_spec test n ok (sweep test n x l) i
    refine ⟨ih.1.trans a,?_⟩
    rw [e]
    intro j hj
    by_cases h : j = i
    · subst j; simp [b]
    have old : j ∈ l := by simpa [h] using hj
    simpa only [Function.update_of_ne h] using ih.2 j old

end Sweep

noncomputable section
open scoped Classical
variable [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype α]

/-- Run the executable sweep with the mathematical matrix rank as oracle. -/
def descend (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ) (x : α → K) (l : List α) :
    α → ℕ :=
  (sweep (fun y => (affine K B A y).rank) (Fintype.card κ) x l).2

theorem rank_descent (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ) (x : α → K)
    (l : List α) (all : ∀ i, i ∈ l) :
    (∀ i, descend B A x l i ≤ Fintype.card κ) ∧
      (affine K B A x).rank ≤ (affine ℚ B A (fun i => (descend B A x l i : ℚ))).rank := by
  let test (y : α → K) := (affine K B A y).rank
  obtain ⟨h,r⟩ := sweep_spec test (Fintype.card κ) (coordinate_candidate B A) x l
  refine ⟨fun i => (r i (all i)).1,?_⟩
  have eq : (sweep test (Fintype.card κ) x l).1 = fun i => (descend B A x l i : K) :=
    funext fun i => (r i (all i)).2
  rw [← rank_rat_map K,affine_map]
  rw [eq] at h
  exact h

end
end Rigidity.E3.PC
