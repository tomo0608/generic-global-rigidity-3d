import Rigidity.Euclidean3.Complexity.PartialCommutation.PCGraph
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

/-- Three consecutive sizes starting at an odd number are pairwise
coprime. The common baseline is divisible by all input dimensions. -/
def offset (d : Fin 3 → ℕ) (r : ℕ) := 2 * (32*r+1) * Block.volume d
def shape (d : Fin 3 → ℕ) (r : ℕ) (i : Fin 3) := offset d r + 1 + i.val

lemma shape_pos (d : Fin 3 → ℕ) (r : ℕ) (i : Fin 3) : 0 < shape d r i := by
  unfold shape
  omega

lemma shape_coprime (d : Fin 3 → ℕ) (r : ℕ) :
    Pairwise fun i j => Nat.Coprime (shape d r i) (shape d r j) := by
  have s (z : ℕ) : Nat.Coprime z (z+1) := Nat.coprime_self_add_right.mpr (by simp)
  have t : Nat.Coprime (offset d r+1) (offset d r+1+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr
      ⟨(32*r+1)*Block.volume d,by unfold offset; ring⟩)
  intro i j ne
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact s _ | exact (s _).symm | exact t | exact t.symm

lemma copies_lower (d : Fin 3 → ℕ) (r : ℕ) :
    (offset d r)^3 ≤ (∏ i, shape d r i / d i) * Block.volume d := by
  have a (i : Fin 3) : d i ∣ offset d r := by
    unfold offset
    rw [Block.volume_eq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem d (mem_univ i)) _
  rw [Block.volume_eq,← prod_mul_distrib]
  have h (i : Fin 3) (_ : i ∈ univ) : offset d r ≤ shape d r i / d i * d i := by
    have g : offset d r / d i ≤ shape d r i / d i :=
      Nat.div_le_div_right (by unfold shape; omega)
    exact (Nat.div_mul_cancel (a i)).symm.le.trans (Nat.mul_le_mul_right _ g)
  simpa using prod_le_prod (fun _ _ => Nat.zero_le _) h

lemma padding_slack {e m : ℕ} (ep : 0 < e) (eq : m = 2 * (32*r+1) * e) :
    r * e * (m+3)^3 < (r*e+1) * m^3 := by
  have mp : 0 < m := by rw [eq]; positivity
  have space : 63 * (r * e) < m := by
    rw [eq]
    nlinarith
  have a : (m+3)^3 ≤ m^3 + 63*m^2 := by
    nlinarith [Nat.mul_le_mul_left m (show 1 ≤ m from mp)]
  have b := Nat.mul_lt_mul_of_pos_right space (show 0 < m^2 by positivity)
  calc
    _ ≤ r * e * (m^3 + 63*m^2) := Nat.mul_le_mul_left _ a
    _ = r*e*m^3 + 63*(r*e)*m^2 := by ring
    _ < r*e*m^3 + m*m^2 := Nat.add_lt_add_left b _
    _ = _ := by ring

lemma shape_density {q : ℕ} (pos : ∀ i, 0 < d i) (h : r * Block.volume d < q) :
    r * Block.volume (shape d r) < (∏ i, shape d r i / d i) * q := by
  have ep : 0 < Block.volume d := by
    rw [Block.volume_eq]
    exact prod_pos fun i _ => pos i
  have up : Block.volume (shape d r) ≤ (offset d r + 3)^3 := by
    rw [Block.volume_eq]
    have b (i : Fin 3) (_ : i ∈ univ) : shape d r i ≤ offset d r + 3 := by
      unfold shape
      omega
    simpa using prod_le_prod (fun _ _ => Nat.zero_le _) b
  apply Nat.lt_of_mul_lt_mul_right (a := Block.volume d)
  calc
    _ = r * Block.volume d * Block.volume (shape d r) := by ring
    _ ≤ r * Block.volume d * (offset d r + 3)^3 := Nat.mul_le_mul_left _ up
    _ < (r*Block.volume d+1) * (offset d r)^3 := padding_slack ep rfl
    _ ≤ q * ((∏ i, shape d r i / d i) * Block.volume d) := Nat.mul_le_mul h (copies_lower d r)
    _ = _ := by ring

end Rigidity.E3.PC
