import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinaryCarry

/-! Exact arithmetic invariants for each processed prefix. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

theorem carry_inv (u v : Word) (i : ℕ) :
    value (u.take i) + value (v.take i) =
    value (state false u v i).tail + 2^i * (low (state false u v i)).toNat := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [value_take_succ,value_take_succ,result_succ,flag_succ,pow_succ]
    cases a : digit u i <;> cases b : digit v i <;> cases c : low (state false u v i) <;>
      simp [flag,outBit,c] at ih ⊢ <;> omega

theorem borrow_inv (u v : Word) (i : ℕ) :
    value (u.take i) + 2^i * (low (state true u v i)).toNat =
    value (v.take i) + value (state true u v i).tail := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [value_take_succ,value_take_succ,result_succ,flag_succ,pow_succ]
    cases a : digit u i <;> cases b : digit v i <;> cases c : low (state true u v i) <;>
      simp [flag,outBit,c] at ih ⊢ <;> omega

def run (borrow : Bool) (u v : Word) := state borrow u v (u ++ v).length

theorem run_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) (borrow : Bool) :
    Computes (fun x => run borrow (u x) (v x)) :=
  state_computes hu hv (hu.append hv) borrow

theorem sum_value (u v : Word) :
    value ((run false u v).tail ++ [low (run false u v)]) = value u + value v := by
  unfold run
  rw [value_append,result_length]
  have h := carry_inv u v (u ++ v).length
  rw [List.take_of_length_le (by simp),List.take_of_length_le (by simp)] at h
  simpa [value_cons] using h.symm

theorem diff_value (u v : Word) :
    value u + 2^(u ++ v).length * (low (run true u v)).toNat =
    value v + value (run true u v).tail := by
  have h := borrow_inv u v (u ++ v).length
  rw [List.take_of_length_le (by simp),List.take_of_length_le (by simp)] at h
  exact h

theorem borrowed (u v : Word) : low (run true u v) = true ↔ value u < value v := by
  have e := diff_value u v
  have len : (run true u v).tail.length = (u ++ v).length := result_length _ _ _ _
  have bound := value_lt (run true u v).tail
  rw [len] at bound
  cases b : low (run true u v) <;> simp [b] at e bound ⊢ <;> omega

theorem sub_value (u v : Word) :
    value (if low (run true u v) then [] else (run true u v).tail) = value u - value v := by
  split
  · rename_i hb
    exact (Nat.sub_eq_zero_of_le ((borrowed u v).mp hb).le).symm
  rename_i hb
  have h := diff_value u v
  have e : low (run true u v) = false := Bool.eq_false_iff.mpr hb
  simp [e] at h
  omega

end Binary
end Rigidity.E3.Poly
