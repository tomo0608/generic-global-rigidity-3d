import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSystem
import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank

/-! Independent padding of the three substitution sizes. Each block
matrix is repeated along its diagonal. Selecting only complete copies
gives a block-diagonal minor of the enlarged evaluation. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace Rigidity.E3.PC
variable {α ι κ : Type} {d D : Fin 3 → ℕ}

def padBlock (n m : ℕ) (L : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  .of fun a b => if pos : 0 < n then
    if a.val / n = b.val / n then
      L ⟨a.val % n,Nat.mod_lt _ pos⟩ ⟨b.val % n,Nat.mod_lt _ pos⟩
    else 0
  else 0

def padPoint (d D : Fin 3 → ℕ) (M : Point α d) : Point α D :=
  fun k i => padBlock (d k) (D k) (M k i)

namespace Padding

variable {m n : ℕ}

def slot (q : Fin (m/n)) (a : Fin n) : Fin m :=
  ⟨a.val + n * q.val,calc
    a.val + n * q.val < n + n * q.val := Nat.add_lt_add_right a.isLt _
    _ = n * (q.val + 1) := by rw [Nat.mul_succ,add_comm]
    _ ≤ n * (m / n) := Nat.mul_le_mul_left n q.isLt
    _ ≤ m := Nat.mul_div_le m n⟩

lemma slot_div (pos : 0 < n) (q : Fin (m/n)) (a : Fin n) :
    (slot (m := m) q a).val / n = q.val := by
  simp only [slot,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt a.isLt,zero_add]

lemma slot_mod (q : Fin (m/n)) (a : Fin n) :
    (slot (m := m) q a).val % n = a.val := by
  simp only [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]

lemma slot_eq (pos : 0 < n) (q r : Fin (m/n)) (a b : Fin n) :
    slot (m := m) q a = slot (m := m) r b ↔ q = r ∧ a = b := by
  refine ⟨fun h => ⟨Fin.ext ?_,Fin.ext ?_⟩,by rintro ⟨rfl,rfl⟩; rfl⟩
  · rw [← slot_div (m := m) pos q a,h,slot_div pos]
  rw [← slot_mod (m := m) q a,h,slot_mod]

lemma block_entry (pos : 0 < n) (q r : Fin (m/n)) (a b : Fin n)
    (L : Matrix (Fin n) (Fin n) ℚ) :
    padBlock n m L (slot q a) (slot r b) = if q = r then L a b else 0 := by
  simp only [padBlock,of_apply,dif_pos pos,slot_div pos,← Fin.ext_iff]
  have u : (⟨(slot (m := m) q a).val % n,Nat.mod_lt _ pos⟩ : Fin n) = a :=
    Fin.ext (slot_mod _ _)
  have v : (⟨(slot (m := m) r b).val % n,Nat.mod_lt _ pos⟩ : Fin n) = b :=
    Fin.ext (slot_mod _ _)
  rw [u,v]

abbrev Copies (d D : Fin 3 → ℕ) := ∀ k, Fin (D k / d k)

def pack (q : Copies d D) (a : Block.TensorIndex d) : Block.TensorIndex D :=
  fun k => slot (q k) (a k)

lemma pack_eq (pos : ∀ k, 0 < d k) (q r : Copies d D) (a b : Block.TensorIndex d) :
    pack q a = pack r b ↔ q = r ∧ a = b := by
  simp only [funext_iff,pack,slot_eq (pos _),forall_and]

lemma embed_entry (pos : ∀ k, 0 < d k) (q r : Copies d D) (a b : Block.TensorIndex d)
    (M : Point α d) (k : Fin 3) (i : α) :
    Block.embed (d := D) k (padPoint d D M k i) (pack q a) (pack r b) =
      if q = r then Block.embed (d := d) k (M k i) a b else 0 := by
  simp only [Block.embed,of_apply,padPoint,pack,slot_eq (pos _),block_entry (pos k)]
  by_cases eq : q = r
  · subst r; simp
  rw [if_neg eq]
  split_ifs with off atK
  · exact (eq (funext fun j => by
      by_cases h : j = k
      · subst j; exact atK
      exact (off j h).1)).elim
  all_goals rfl

variable [Fintype α]

lemma eval_entry (S : System ι κ α) (M : Point α d) (pos : ∀ k, 0 < d k)
    (q r : Copies d D) (a : ι × Block.TensorIndex d) (b : κ × Block.TensorIndex d) :
    S.eval (padPoint d D M) (a.1,pack q a.2) (b.1,pack r b.2) =
      if q = r then S.eval M a b else 0 := by
  simp only [System.eval,of_apply,pack_eq pos,embed_entry pos]
  by_cases eq : q = r <;> simp [eq]

def unpackRow (a : (ι × Block.TensorIndex d) × Copies d D) : ι × Block.TensorIndex D :=
  (a.1.1,pack a.2 a.1.2)

lemma eval_submatrix (S : System ι κ α) (M : Point α d) (pos : ∀ k, 0 < d k) :
    (S.eval (padPoint d D M)).submatrix (unpackRow (d := d)) (unpackRow (d := d)) =
      blockDiagonal (fun _ : Copies d D => S.eval M) := by
  ext a b
  rw [submatrix_apply,blockDiagonal_apply]
  exact eval_entry S M pos _ _ _ _

end Padding

theorem rank_submatrix_mono {K ι' κ' : Type} [Field K] [Fintype ι] [Fintype ι'] [Fintype κ'] [Fintype κ]
    (A : Matrix ι κ K) (r : ι' → ι) (c : κ' → κ) :
    (A.submatrix r c).rank ≤ A.rank := by
  obtain ⟨s,t,h⟩ := rank_minor (A.submatrix r c)
  rw [submatrix_submatrix] at h
  exact minor_le_rank _ h

theorem copies_rank_le {K : Type} [Field K] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ K) (J : Type) [Fintype J] [DecidableEq J] :
    Fintype.card J * A.rank ≤ (blockDiagonal (fun _ : J => A)).rank := by
  obtain ⟨r,c,h⟩ := rank_minor A
  let R : Fin A.rank × J → ι × J := Prod.map r id
  let C : Fin A.rank × J → κ × J := Prod.map c id
  have sub : (blockDiagonal (fun _ : J => A)).submatrix R C =
      blockDiagonal (fun _ : J => A.submatrix r c) := by
    ext x y
    simp only [submatrix_apply,blockDiagonal_apply,R,C,Prod.map,id_eq]
  have count : Fintype.card (Fin A.rank × J) = Fintype.card J * A.rank := by
    rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
  let e := (Fintype.equivFinOfCardEq count).symm
  apply minor_le_rank _ (r := R ∘ e) (c := C ∘ e)
  rw [← submatrix_submatrix,sub,det_submatrix_equiv_self,det_blockDiagonal]
  exact prod_ne_zero_iff.mpr fun _ _ => h

theorem pad_rank [Fintype ι] [Fintype κ] [Fintype α] (S : System ι κ α)
    (d D : Fin 3 → ℕ) (M : Point α d) (pos : ∀ k, 0 < d k) :
    (∏ k, D k / d k) * (S.eval M).rank ≤ (S.eval (padPoint d D M)).rank := by
  have lower := copies_rank_le (S.eval M) (Padding.Copies d D)
  rw [← Padding.eval_submatrix S M pos] at lower
  have card : Fintype.card (Padding.Copies d D) = ∏ k, D k / d k := by
    simp [Padding.Copies,Fintype.card_pi]
  rw [card] at lower
  exact lower.trans (rank_submatrix_mono _ _ _)

end Rigidity.E3.PC
