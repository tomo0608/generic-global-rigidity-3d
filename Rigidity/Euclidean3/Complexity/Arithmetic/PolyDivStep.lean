import Rigidity.Euclidean3.Complexity.Arithmetic.PolyDivPair

/-! Long division from most significant to least significant bit. The
registers store the quotient and remainder of the processed prefix.
The candidate remainder is below twice a positive divisor, so a single
subtraction suffices at each bit. -/
open Finset Polynomial
namespace Rigidity.E3.Poly
namespace Binary
variable {m n : ℕ}

def divStep (b : Bool) (s : Word) (d : ℕ) : Word :=
  let t := 2 * sndNat s + b.toNat
  let q := 2 * fstNat s
  if d = 0 then registers 0 t
  else if t < d then registers q t
  else registers (q+1) (t-d)

theorem divStep_computes {s : Args m → Word} {d : Args m → ℕ}
    (hs : Computes s) (hd : ComputesBin d) (b : Bool) :
    Computes (fun x => divStep b (s x) (d x)) := by
  have q := (ComputesBin.const 2).mul (fst_computes hs)
  have t := ((ComputesBin.const 2).mul (snd_computes hs)).add (ComputesBin.const b.toNat)
  exact hd.ifEq (ComputesBin.const 0) (registers_computes (ComputesBin.const 0) t)
    (t.ifLt hd (registers_computes q t)
      (registers_computes (q.add (ComputesBin.const 1)) (t.sub hd)))

theorem divStep_spec (b : Bool) (a d : ℕ) :
    divStep b (registers (a/d) (a%d)) d =
      registers ((2*a+b.toNat)/d) ((2*a+b.toNat)%d) := by
  simp only [divStep,fst_registers,snd_registers]
  by_cases dz : d = 0
  · simp [dz]
  rw [if_neg dz]
  have dp := Nat.pos_of_ne_zero dz
  have eq := Nat.div_add_mod a d
  have lt := Nat.mod_lt a dp
  have bit : b.toNat ≤ 1 := by cases b <;> decide
  split
  · rename_i small
    have id : 2 * (a%d) + b.toNat + d * (2*(a/d)) = 2*a + b.toNat := by
      rw [show d * (2*(a/d)) = 2 * (d*(a/d)) by ring]
      omega
    obtain ⟨q,r⟩ := (Nat.div_mod_unique dp).mpr ⟨id,small⟩
    rw [q,r]
  rename_i large
  have id : 2 * (a%d) + b.toNat - d + d * (2*(a/d)+1) = 2*a+b.toNat := by
    rw [show d * (2*(a/d)+1) = 2 * (d*(a/d)) + d by ring]
    omega
  obtain ⟨q,r⟩ := (Nat.div_mod_unique dp).mpr ⟨id,by omega⟩
  rw [q,r]

def divState (u v : Word) : Word :=
  registers (value u / value v) (value u % value v)

theorem divState_length (u v : Word) :
    (divState u v).length ≤ u.length + 1 + (u.length + u.length) :=
  registers_bound ((Nat.div_le_self _ _).trans_lt (value_lt u))
    ((Nat.mod_le _ _).trans_lt (value_lt u))

theorem divState_computes {u v : Args m → Word} (hu : Computes u) (hv : Computes v) :
    Computes (fun x => divState (u x) (v x)) := by
  obtain ⟨p,hp⟩ := hu.length
  let step := fun b (z : Args (m+1)) => divStep b (z 0) (value (v (Fin.tail z)))
  have hi : Computes (fun x => divState [] (v x)) :=
    (const (registers 0 0)).congr (by simp [divState])
  refine foldR hu (fun x w => divState w (v x)) step hi
    (fun b => divStep_computes (proj 0) hv.weaken.binValue b) (p+1+(p+p)) ?_ ?_
  · intro x w h
    apply (divState_length _ _).trans
    simp only [eval_add,eval_one]
    have := hp x
    omega
  intro x b w
  simp only [step,Fin.cons_zero,Fin.tail_cons,divState,value_cons,divStep_spec]

end Binary
end Rigidity.E3.Poly
