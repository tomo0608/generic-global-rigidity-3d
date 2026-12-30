import Rigidity.Euclidean3.Complexity.LinearAlgebra.DBTReduction
import Rigidity.Euclidean3.Complexity.Tensors.PolySplitIndex

/-! Recover a rational system from the fixed-width ternary pencil encoding.
The row and column ordering is the existing concatenation of rectangles.
One unary address identifies each of the two bits of a coefficient. -/
noncomputable section
open Finset Matrix
namespace Rigidity.E3.Poly
variable {m n : ℕ}
def pencilSide (n : ℕ) := n*n + 3*n

def pencilIndex (n : ℕ) (a : Fin (pencilSide n)) : E3.Block.Ix n :=
  (ixOrder n)[a.val]'(by rw [ixOrder_length]; exact a.isLt)

def pencilEquiv (n : ℕ) : Fin (pencilSide n) ≃ E3.Block.Ix n :=
  Equiv.ofBijective (pencilIndex n) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro b
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (mem_ixOrder b)
      exact ⟨⟨i,by rw [ixOrder_length] at hi; exact hi⟩,e⟩
    · simp [E3.Block.Ix,pencilSide,Nat.mul_comm])

def pencilAddr (n u v k i t : ℕ) :=
  n+1 + (u*(pencilSide n*(3*(n*2))) + (v*(3*(n*2)) + (k*(n*2) + (i*2+t))))

def pencilCoeff (w : Word) (n : ℕ) : Triple :=
  fun k i u v =>
    if w[pencilAddr n u v k.val i 0]? = some true then -1
    else if w[pencilAddr n u v k.val i 1]? = some true then 1 else 0

private lemma chunk_bit {α : Type} (l : List α) (f : α → Word) {s : ℕ}
    (len : ∀ x, (f x).length = s) (i : ℕ) (hi : i < l.length) (t : ℕ) (ht : t < s) :
    (l.flatMap f)[i*s+t]? = (f l[i])[t]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [zero_mul,zero_add,List.getElem_cons_zero,List.getElem?_append_left (by rw [len]; exact ht)]
    | succ i =>
      rw [List.getElem_cons_succ,Nat.succ_mul,List.getElem?_append_right (by rw [len]; omega),len,
        show i*s+s+t-s = i*s+t by omega]
      exact ih _ (by simpa using hi)

private lemma chunk_lt {i t n s : ℕ} (hi : i < n) (ht : t < s) :
    i*s+t < n*s := by
  apply (Nat.add_lt_add_left ht (i*s)).trans_le
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right s hi

theorem encodePencil_bit (B : E3.Block.Pencil n) (u v : Fin (pencilSide n)) (k : Fin 3)
    (i : Fin n) (t : ℕ) (ht : t < 2) :
    (encodePencil B)[pencilAddr n u v k i t]? =
      (encodeCoeff (B (pencilEquiv n u) (pencilEquiv n v) k i))[t]? := by
  let col := fun (a b : E3.Block.Ix n) (l : Fin 3) =>
    (List.finRange n).flatMap (fun j => encodeCoeff (B a b l j))
  let cell := fun (a b : E3.Block.Ix n) => (List.finRange 3).flatMap (col a b)
  let row := fun a => (ixOrder n).flatMap (cell a)
  have lc (a b l) : (col a b l).length = n*2 := by
    rw [show col a b l = _ from rfl,chunk_length _ _ (s := 2) (by simp),List.length_finRange]
  have le (a b) : (cell a b).length = 3*(n*2) := by
    rw [show cell a b = _ from rfl,chunk_length _ _ (lc a b),List.length_finRange]
  have lr (a) : (row a).length = pencilSide n*(3*(n*2)) := by
    rw [show row a = _ from rfl,chunk_length _ _ (le a),ixOrder_length,pencilSide]
  have hx (a : Fin (pencilSide n)) : a.val < (ixOrder n).length := by
    rw [ixOrder_length]; exact a.isLt
  have hk : k.val < (List.finRange 3).length := by rw [List.length_finRange]; exact k.isLt
  have hi : i.val < (List.finRange n).length := by rw [List.length_finRange]; exact i.isLt
  have ti := chunk_lt i.isLt ht
  have tk := chunk_lt k.isLt ti
  have tv := chunk_lt v.isLt tk
  change (header n ++ (ixOrder n).flatMap row)[pencilAddr n u v k i t]? = _
  rw [pencilAddr,List.getElem?_append_right (by rw [header_length]; omega),
    header_length,Nat.add_sub_cancel_left,chunk_bit _ _ lr _ (hx u) _ tv]
  unfold row
  rw [chunk_bit _ _ (le _) _ (hx v) _ tk]
  unfold cell
  rw [chunk_bit _ _ (lc _ _) _ hk _ ti]
  unfold col
  rw [chunk_bit _ _ (s := 2) (by simp) _ hi _ ht]
  simp only [List.getElem_finRange]
  rfl

theorem pencilCoeff_encode (B : E3.Block.Pencil n) (h : Ternary B)
    (u v : Fin (pencilSide n)) (k : Fin 3) (i : Fin n) :
    pencilCoeff (encodePencil B) n k i u v =
      (B (pencilEquiv n u) (pencilEquiv n v) k i : ℚ) := by
  rw [pencilCoeff,encodePencil_bit B u v k i 0 (by decide),encodePencil_bit B u v k i 1 (by decide)]
  rcases h (pencilEquiv n u) (pencilEquiv n v) k i with e|e|e <;> simp [e,encodeCoeff]

section Complexity
variable {w : Args m → Word} {d u v i : Args m → ℕ}

theorem ComputesNat.pencilSide (hd : ComputesNat d) :
    ComputesNat (fun x => Poly.pencilSide (d x)) :=
  (hd.mul hd).add ((ComputesNat.const 3).mul hd)

theorem computes_pencilAddr (hd : ComputesNat d) (hu : ComputesNat u) (hv : ComputesNat v)
    (k : Fin 3) (hi : ComputesNat i) (t : ℕ) :
    ComputesNat (fun x => pencilAddr (d x) (u x) (v x) k (i x) t) := by
  have block := hd.mul (ComputesNat.const 2)
  have cell := (ComputesNat.const 3).mul block
  exact (hd.add (.const 1)).add ((hu.mul (hd.pencilSide.mul cell)).add
    ((hv.mul cell).add (((ComputesNat.const k.val).mul block).add
      ((hi.mul (.const 2)).add (.const t)))))

theorem computes_pencilCoeff_entry (hw : Computes w) (hd : ComputesNat d) (k : Fin 3)
    (hi : ComputesNat i) (hu : ComputesNat u) (hv : ComputesNat v) :
    ComputesRat (fun x => pencilCoeff (w x) (d x) k (i x) (u x) (v x)) := by
  have addr := computes_pencilAddr hd hu hv k hi
  apply (hw.ifSet (addr 0) (const (encodeRat (-1)))
    (hw.ifSet (addr 1) (const (encodeRat 1)) (const (encodeRat 0)))).congr
  intro x
  simp only [pencilCoeff,apply_ite encodeRat]

theorem computes_pencilCoeff (hw : Computes w) (hd : ComputesNat d) :
    ComputesTriple (fun x => pencilCoeff (w x) (d x)) :=
  fun k => computes_pencilCoeff_entry hw.weaken.weaken.weaken hd.weaken.weaken.weaken k
    (proj _).natLength (proj _).natLength (proj _).natLength

end Complexity

def pencilSystem (w : Word) (n : ℕ) :=
  tableSystem (pencilSide n) (pencilSide n) n 0 (pencilCoeff w n)

theorem pencilSystem_eval (B : E3.Block.Pencil n) (h : Ternary B)
    {d : TensorDims} (M : PC.Point (Fin n) d) :
    (pencilSystem (encodePencil B) n).eval M =
      ((PC.ofPencil B).eval M).submatrix
        ((pencilEquiv n).prodCongr (Equiv.refl (Block.TensorIndex d)))
        ((pencilEquiv n).prodCongr (Equiv.refl (Block.TensorIndex d))) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [pencilSystem,tableSystem,PC.ofPencil,PC.System.eval,toMatrix,of_apply,
    submatrix_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map,pencilCoeff_encode B h]
  rfl

theorem pencilSystem_rank (B : E3.Block.Pencil n) (h : Ternary B)
    {d : TensorDims} (M : PC.Point (Fin n) d) :
    ((pencilSystem (encodePencil B) n).eval M).rank = ((PC.ofPencil B).eval M).rank := by
  rw [pencilSystem_eval B h,Matrix.rank_submatrix]

theorem pencilSystem_pcRank (B : E3.Block.Pencil n) (h : Ternary B) :
    (pencilSystem (encodePencil B) n).pcRank = (PC.ofPencil B).pcRank := by
  apply le_antisymm
  · rw [PC.System.pcRank_le]
    intro d M
    rw [pencilSystem_rank B h]
    exact ((PC.ofPencil B).pcRank_le (r := (PC.ofPencil B).pcRank)).mp le_rfl d M
  rw [PC.System.pcRank_le]
  intro d M
  rw [← pencilSystem_rank B h]
  exact ((pencilSystem (encodePencil B) n).pcRank_le
    (r := (pencilSystem (encodePencil B) n).pcRank)).mp le_rfl d M

/-- Uniformity over dimensions and entry algorithms, with the dimensions
and the coefficient indices supplied in unary. -/
def TableRankTime : Prop :=
  ∀ {m : ℕ} {r c a : Args m → ℕ} {B : Args m → Table} {A : Args m → Triple},
    ComputesNat r → ComputesNat c → ComputesNat a → ComputesTable B → ComputesTriple A →
    ComputesNat (fun x => (tableSystem (r x) (c x) (a x) (B x) (A x)).pcRank)

def pencilAnswer (w : Word) : Word := unary (pencilSystem w (dimension w)).pcRank

theorem pencilAnswer_computes (time : TableRankTime) {w : Args m → Word} (hw : Computes w) :
    Computes (fun x => pencilAnswer (w x)) := by
  have hd := hw.dimension
  have zero : ComputesTable (fun _ : Args m => 0) := ComputesRat.const 0
  exact time hd.pencilSide hd.pencilSide hd zero (computes_pencilCoeff hw hd)

theorem pencilAnswer_encode (B : E3.Block.Pencil n) (h : Ternary B) :
    pencilAnswer (encodePencil B) = unary (PC.ofPencil B).pcRank := by
  rw [pencilAnswer,encodePencil_dimension,pencilSystem_pcRank B h]

theorem dbt32_of_tableRank (time : TableRankTime) : Source.dbt32 :=
  dbt32_of_pencil pencilAnswer (pencilAnswer_computes time (proj 0)) pencilAnswer_encode


/-- The two equality bits retain precisely the coefficients ±1. All other
integers have the same code as zero. -/
def ternaryPart (B : E3.Block.Pencil n) : E3.Block.Pencil n :=
  fun a b k i => if B a b k i = -1 then -1 else if B a b k i = 1 then 1 else 0

theorem ternaryPart_ternary (B : E3.Block.Pencil n) : Ternary (ternaryPart B) := by
  intro a b k i
  unfold ternaryPart
  split_ifs <;> simp

theorem encode_ternaryPart (B : E3.Block.Pencil n) :
    encodePencil (ternaryPart B) = encodePencil B := by
  have e (a b k i) : encodeCoeff (ternaryPart B a b k i) = encodeCoeff (B a b k i) := by
    unfold ternaryPart
    split_ifs with neg pos <;> simp_all only [encodeCoeff,decide_true,decide_false]
    simp [neg,pos]
  simp only [encodePencil,e]

theorem pencilSystem_pcRank_all (B : E3.Block.Pencil n) :
    (pencilSystem (encodePencil B) n).pcRank = (PC.ofPencil (ternaryPart B)).pcRank := by
  rw [← encode_ternaryPart B,pencilSystem_pcRank _ (ternaryPart_ternary B)]

end Rigidity.E3.Poly
