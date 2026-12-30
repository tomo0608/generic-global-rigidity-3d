import Rigidity.Euclidean3.Complexity.Matrices.PolyMatrixFields

/-! A rectangular rational matrix starts with the row and column counts,
followed by variable-width fields in row-major order. Positions outside
the encoded rectangle read as zero. The two dimensions are independent,
so the format includes zero-row and zero-column matrices. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

abbrev Table := ℕ → ℕ → ℚ

def trim (r c : ℕ) (A : Table) : Table :=
  fun i j => if i < r ∧ j < c then A i j else 0

def matrixBody (r c : ℕ) (A : Table) : Word :=
  enumerate r fun i => fields c (fun j => encodeRat (A i j))

def encodeMatrix (r c : ℕ) (A : Table) : Word :=
  header r ++ (header c ++ matrixBody r c A)

def unmark (w : Word) : Word := w.drop (dimension w + 1)

def rows (w : Word) : ℕ := dimension w

def cols (w : Word) : ℕ := dimension (unmark w)

def entry (w : Word) : Table :=
  trim (rows w) (cols w) fun i j =>
    decodeRat (leftWord (skipFields (i * cols w + j) (unmark (unmark w))))

@[simp] theorem unmark_header (n : ℕ) (w : Word) : unmark (header n ++ w) = w := by
  rw [unmark,dimension_header,List.drop_left' (header_length _)]

@[simp] theorem rows_encode (r c : ℕ) (A : Table) : rows (encodeMatrix r c A) = r :=
  dimension_header _ _

@[simp] theorem cols_encode (r c : ℕ) (A : Table) : cols (encodeMatrix r c A) = c := by
  rw [cols,encodeMatrix,unmark_header,dimension_header]

lemma matrixBody_succ (r c : ℕ) (A : Table) :
    matrixBody (r+1) c A = matrixBody r c A ++ fields c (fun j => encodeRat (A r j)) :=
  enumerate_succ _ _

lemma skip_body (r c : ℕ) (A : Table) (v : Word) :
    skipFields (r*c) (matrixBody r c A ++ v) = v := by
  induction r generalizing v with
  | zero => rw [Nat.zero_mul]; rfl
  | succ r ih =>
    rw [matrixBody_succ,List.append_assoc,Nat.succ_mul,skipFields_add,ih,skip_fields]

lemma read_body {i j r c : ℕ} (hi : i < r) (hj : j < c) (A : Table) (v : Word) :
    leftWord (skipFields (i*c+j) (matrixBody r c A ++ v)) = encodeRat (A i j) := by
  induction r generalizing v with
  | zero => omega
  | succ r ih =>
    rw [matrixBody_succ,List.append_assoc]
    by_cases e : i = r
    · rw [e,skipFields_add,skip_body,read_fields hj]
    exact ih (by omega) _

theorem entry_encode (r c : ℕ) (A : Table) :
    entry (encodeMatrix r c A) = trim r c A := by
  funext i j
  rw [entry,rows_encode,cols_encode,encodeMatrix,unmark_header,unmark_header]
  unfold trim
  split
  · rename_i h
    have eq := read_body h.1 h.2 A []
    rw [List.append_nil] at eq
    simp only [eq,decode_encodeRat]
  rfl

theorem entry_encode_of_lt {r c i j : ℕ} (A : Table) (hi : i < r) (hj : j < c) :
    entry (encodeMatrix r c A) i j = A i j := by
  rw [entry_encode,trim,if_pos ⟨hi,hj⟩]

theorem encodeMatrix_congr {r c : ℕ} {A B : Table}
    (h : ∀ i, i < r → ∀ j, j < c → A i j = B i j) :
    encodeMatrix r c A = encodeMatrix r c B := by
  simp only [encodeMatrix,matrixBody,fields,enumerate]
  congr 1
  congr 1
  apply List.flatMap_congr
  intro i hi
  apply List.flatMap_congr
  intro j hj
  rw [h i (List.mem_range.mp hi) j (List.mem_range.mp hj)]

@[simp] theorem encodeMatrix_trim (r c : ℕ) (A : Table) :
    encodeMatrix r c (trim r c A) = encodeMatrix r c A :=
  encodeMatrix_congr (fun _ hi _ hj => if_pos ⟨hi,hj⟩)

theorem encodeMatrix_eq_iff {r c p q : ℕ} {A B : Table} :
    encodeMatrix r c A = encodeMatrix p q B ↔
      r = p ∧ c = q ∧ ∀ i, i < r → ∀ j, j < c → A i j = B i j := by
  constructor
  · intro h
    have e : r = p := by simpa using congrArg rows h
    have d : c = q := by simpa using congrArg cols h
    subst p q
    refine ⟨rfl,rfl,?_⟩
    intro i hi j hj
    rw [← entry_encode_of_lt A hi hj,h,entry_encode_of_lt B hi hj]
  rintro ⟨rfl,rfl,eq⟩
  exact encodeMatrix_congr eq

end Rigidity.E3.Poly
