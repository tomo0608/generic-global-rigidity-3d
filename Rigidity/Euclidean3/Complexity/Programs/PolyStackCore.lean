import Rigidity.Euclidean3.Complexity.Programs.PolyTables

/-! Concatenate a family of rectangular tables down the row axis.
A block index and a local row are recovered by quotient and remainder.
All statements include zero-sized rectangles. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

def stack (r : ℕ) (M : Tables) : Table := fun i j => M (i/r) (i%r) j

def unstack (r : ℕ) (B : Table) : Tables := fun l i j => B (l*r+i) j

def cutTables (a r c : ℕ) (M : Tables) : Tables :=
  fun l i j => if l < a ∧ i < r ∧ j < c then M l i j else 0

theorem stack_row_lt {a r l i : ℕ} (hl : l < a) (hi : i < r) : l*r+i < a*r := by
  have h := Nat.mul_le_mul_right r (show l+1 ≤ a from hl)
  rw [Nat.succ_mul] at h
  omega

theorem stack_row_bounds {a r t : ℕ} (ht : t < a*r) : t/r < a ∧ t%r < r := by
  have pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr ht,Nat.mod_lt _ pos⟩

theorem stack_apply {r i : ℕ} (M : Tables) (l j : ℕ) (hi : i < r) :
    stack r M (l*r+i) j = M l i j := by
  have pos : 0 < r := Nat.zero_lt_of_lt hi
  rw [stack,Nat.mul_comm l r,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem unstack_entry_encode {a r c l i j : ℕ} (M : Tables)
    (hl : l < a) (hi : i < r) (hj : j < c) :
    unstack r (entry (encodeMatrix (a*r) c (stack r M))) l i j = M l i j := by
  rw [unstack,entry_encode_of_lt _ (stack_row_lt hl hi) hj,stack_apply _ _ _ hi]

theorem stack_unstack (r : ℕ) (B : Table) : stack r (unstack r B) = B := by
  funext i j
  rw [stack,unstack,Nat.mul_comm,Nat.div_add_mod]

theorem cut_unstack_entry (a r c : ℕ) (M : Tables) :
    cutTables a r c (unstack r (entry (encodeMatrix (a*r) c (stack r M)))) = cutTables a r c M := by
  funext l i j
  unfold cutTables
  split
  · rename_i h
    exact unstack_entry_encode _ h.1 h.2.1 h.2.2
  rfl

theorem encodeMatrix_stack_cut (a r c : ℕ) (M : Tables) :
    encodeMatrix (a*r) c (stack r (cutTables a r c M)) = encodeMatrix (a*r) c (stack r M) := by
  apply encodeMatrix_congr
  intro t ht j hj
  obtain ⟨hl,hi⟩ := stack_row_bounds ht
  exact if_pos ⟨hl,hi,hj⟩

variable {M : Args m → Tables} {B : Args m → Table} {a r c : Args m → ℕ}

theorem ComputesTables.stack (hm : ComputesTables M) (hr : ComputesNat r) :
    ComputesTable (fun x => Poly.stack (r x) (M x)) := by
  have t := (proj (Fin.succ (0 : Fin (m+1)))).natLength
  exact (hm.weaken.weaken.atIndex (t.div hr.weaken.weaken)).get
    (t.mod hr.weaken.weaken) (proj 0).natLength

theorem ComputesTable.unstack (hb : ComputesTable B) (hr : ComputesNat r) :
    ComputesTables (fun x => Poly.unstack (r x) (B x)) := by
  have l := (proj (Fin.succ (Fin.succ (0 : Fin (m+1))))).natLength
  have i := (proj (Fin.succ (0 : Fin (m+2)))).natLength
  exact hb.weaken.weaken.weaken.get ((l.mul hr.weaken.weaken.weaken).add i) (proj 0).natLength

theorem ComputesTables.cut (hm : ComputesTables M)
    (ha : ComputesNat a) (hr : ComputesNat r) (hc : ComputesNat c) :
    ComputesTables (fun x => cutTables (a x) (r x) (c x) (M x)) := by
  have l := (proj (Fin.succ (Fin.succ (0 : Fin (m+1))))).natLength
  have i := (proj (Fin.succ (0 : Fin (m+2)))).natLength
  have j := (proj (0 : Fin (m+3))).natLength
  have read := (hm.weaken.weaken.weaken.atIndex l).get i j
  have zero := (ComputesRat.const (m := m+3) 0).bits
  have test := l.ifLt ha.weaken.weaken.weaken (i.ifLt hr.weaken.weaken.weaken
    (j.ifLt hc.weaken.weaken.weaken read.bits zero) zero) zero
  unfold ComputesTables ComputesTable ComputesRat
  apply test.congr
  intro z
  simp only [cutTables,apply_ite encodeRat,ite_and]
  rfl

theorem ComputesTables.height (hm : ComputesTables M)
    (ha : ComputesNat a) (hr : ComputesNat r) (hc : ComputesNat c) :
    ∃ p : Polynomial ℕ, ∀ x l, l < a x → ∀ i, i < r x → ∀ j, j < c x →
      ratHeight (M x l i j) ≤ p.eval (size x) := by
  obtain ⟨p,hp⟩ := ((hm.stack hr).matrix (ha.mul hr) hc).bits.length
  refine ⟨p,?_⟩
  intro x l hl i hi j hj
  rw [← stack_apply (M x) l j hi]
  exact (encoded_height_le _ (stack_row_lt hl hi) hj).trans (hp x)

end Rigidity.E3.Poly
