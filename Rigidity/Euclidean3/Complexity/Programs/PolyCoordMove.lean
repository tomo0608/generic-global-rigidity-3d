import Rigidity.Euclidean3.Complexity.Tensors.PolySelect
import Rigidity.Euclidean3.Complexity.LinearAlgebra.BlowDescent
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


/-- Row-major order on triples (block, row, column). -/
def serial (d l i j : ℕ) := j + d*i + (d*d)*l

def put (d : ℕ) (N : Tables) (n : ℕ) (v : ℚ) : Tables :=
  fun l i j => if serial d l i j = n then v else N l i j

def coordScore (r c a d : ℕ) (B : Table) (A N : Tables) (n v : ℕ) :=
  tableScore r c a d B A (put d N n v)

def moveTables (r c a d : ℕ) (B : Table) (A N : Tables) (n : ℕ) : Tables :=
  put d N n (PC.bestThrough (coordScore r c a d B A N n) (c*d)).1

def sweepTables (r c a d : ℕ) (B : Table) (A N : Tables) : ℕ → Tables
  | 0 => N
  | n+1 => moveTables r c a d B A (sweepTables r c a d B A N n) n

variable {a d : ℕ} {B : Table} {A N M : Tables}

def serialEquiv (a d : ℕ) : (Fin a × Fin d × Fin d) ≃ Fin (a*(d*d)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem serialEquiv_val (t : Fin a × Fin d × Fin d) :
    (serialEquiv a d t).val = serial d t.1 t.2.1 t.2.2 := by
  simp [serialEquiv,serial,finProdFinEquiv]

def flattenTables (a d : ℕ) (N : Tables) (t : Fin a × Fin d × Fin d) :=
  N t.1 t.2.1 t.2.2

theorem flatten_put (t : Fin a × Fin d × Fin d) (v : ℚ) :
    flattenTables a d (put d N (serialEquiv a d t) v) =
      Function.update (flattenTables a d N) t v := by
  funext s
  unfold flattenTables put
  simp only [← serialEquiv_val s,← Fin.ext_iff,(serialEquiv a d).injective.eq_iff]
  by_cases h : s = t
  · subst s; simp
  · simp [h]

def matTables (a r c : ℕ) (A : Tables) (l : Fin a) := toMatrix r c (A l)

theorem tableScore_affine :
    tableScore r c a d B A N =
      (PC.affine ℚ (PC.blowBase d (toMatrix r c B))
        (PC.blowCoeffs d (matTables a r c A)) (flattenTables a d N)).rank := by
  rw [tableScore_eq (toMatrix r c B) (matTables a r c A) (matTables a d d N)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  exact congrArg Matrix.rank (by
    simpa [flattenTables,matTables,toMatrix] using
      PC.blow_as_affine (toMatrix r c B) (matTables a r c A) (matTables a d d N))

theorem moveTables_rank (n : ℕ) (hn : n < a*(d*d)) :
    tableScore r c a d B A N ≤ tableScore r c a d B A (moveTables r c a d B A N n) := by
  let t := (serialEquiv a d).symm ⟨n,hn⟩
  obtain ⟨j,hj,h⟩ := PC.coordinate_candidate (PC.blowBase d (toMatrix r c B))
    (PC.blowCoeffs d (matTables a r c A)) (flattenTables a d N) t
  rw [← flatten_put,show (serialEquiv a d t).val = n by simp [t],
    ← tableScore_affine,← tableScore_affine] at h
  simp only [Fintype.card_prod,Fintype.card_fin] at hj
  obtain ⟨_,eq,hi⟩ := PC.bestThrough_spec (coordScore r c a d B A N n) (c*d)
  exact h.trans ((hi j hj).trans_eq eq)


theorem sweepTables_rank (n : ℕ) (hn : n ≤ a*(d*d)) :
    tableScore r c a d B A N ≤ tableScore r c a d B A (sweepTables r c a d B A N n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [sweepTables]
    exact (ih (by omega)).trans (moveTables_rank n hn)

theorem sweepTables_value (n l i j : ℕ) :
    let v := sweepTables r c a d B A N n l i j
    (n ≤ serial d l i j ∧ v = N l i j) ∨ ∃ z : ℕ, z ≤ c*d ∧ v = z := by
  induction n with
  | zero => exact .inl ⟨Nat.zero_le _,rfl⟩
  | succ n ih =>
    dsimp only at *
    rw [sweepTables,moveTables,put]
    split
    · exact .inr ⟨_,(PC.bestThrough_spec _ _).1,rfl⟩
    rcases ih with ⟨h,e⟩|h
    · exact .inl ⟨by omega,e⟩
    exact .inr h

theorem tableScore_congr (h : ∀ (l : Fin a) (i j : Fin d), N l i j = M l i j) :
    tableScore r c a d B A N = tableScore r c a d B A M := by
  have e : flattenTables a d N = flattenTables a d M := funext fun _ => h _ _ _
  rw [tableScore_affine,tableScore_affine,e]

theorem moveTables_congr (n : ℕ) (h : ∀ (l : Fin a) (i j : Fin d), N l i j = M l i j)
    (l : Fin a) (i j : Fin d) :
    moveTables r c a d B A N n l i j = moveTables r c a d B A M n l i j := by
  have e : coordScore r c a d B A N n = coordScore r c a d B A M n := by
    funext z
    apply tableScore_congr
    intro u v w
    simp only [put,h]
  simp only [moveTables,put,e,h]

theorem ratHeight_cast_le (n : ℕ) : ratHeight (n : ℚ) ≤ n+1 := by
  simp only [ratHeight,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  exact max_le (Nat.size_le.mpr ((Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))) (Nat.size_le.mpr (Nat.one_lt_two_pow (by omega)))

end Rigidity.E3.Poly
