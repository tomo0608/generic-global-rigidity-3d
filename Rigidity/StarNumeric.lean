import Rigidity.StarPacked
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
open Matrix
namespace Rigidity.Star.Packed
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

instance primeP : Fact (Nat.Prime P) := ⟨by unfold P; norm_num⟩

def idx (j : ℕ) : Index :=
  if j < 6 then (0,if j = 0 then 0 else if j < 3 then 1 else 2,
    if j < 3 then Fin.ofNat' 3 (j-1) else Fin.ofNat' 3 (j-3))
  else (Fin.ofNat' 6 ((j+3)/9), Fin.ofNat' 3 ((j+3)/3), Fin.ofNat' 3 j)

def code (i : Index) : ℕ :=
  if i.1 = 0 then i.2.1.val * (i.2.1.val + 1) / 2 + i.2.2.val
  else 9*i.1.val + 3*i.2.1.val + i.2.2.val - 3

lemma valid : ∀ j : Fin 51, retain (idx j.val) ∧ code (idx j.val) = j.val := by decide +kernel

def atIndex (j : Fin 51) : Kept := ⟨idx j.val,(valid j).1⟩

noncomputable def order : Fin 51 ≃ Kept := Equiv.ofBijective atIndex (by
  rw [Fintype.bijective_iff_injective_and_card,kept_card,Fintype.card_fin]
  refine ⟨?_,rfl⟩
  intro i j h
  exact Fin.ext ((valid i).2.symm.trans ((congrArg (fun x : Kept => code x.val) h).trans (valid j).2)))

def sub (x y : ℕ) := x + P - y % P

lemma cast_sub (x y : ℕ) : (sub x y : ZMod P) = (x : ZMod P) - y := by
  unfold sub
  rw [Nat.cast_sub (by have := Nat.mod_lt y (by decide : 0 < P); omega)]
  rw [Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_mod]

def point (j : ℕ) (k : Fin 3) := ![2,3,5] k ^ (j+1) % P
def center (i : Fin 5) (k : Fin 3) := ![7,11,13] k ^ (i.val+1) % P

def dirs (m : ℕ) (s : Pattern) (j : ℕ) : Direction ℕ := fun i k =>
  (if s i k then P-1 else 1) * sub (point j k) (center i k) ^ m % P

def det3 (a b c : Fin 3 → ℕ) :=
  a 0 * sub (b 1*c 2) (b 2*c 1) + a 1 * sub (b 2*c 0) (b 0*c 2) +
  a 2 * sub (b 0*c 1) (b 1*c 0)

def numeric (m : ℕ) (s : Pattern) : Table := fun i j =>
  let g := dirs m s j
  let t := idx i
  det3 (g 0) (g (third t.1)) (g (fourth t.1)) * g (left t.1) t.2.1 * g (right t.1) t.2.2

def centers : Direction (ZMod P) := fun i k => (center i k : ZMod P)
def points : Tests := fun j k => (point (code j.val) k : ℤ)

lemma cast_dirs (m : ℕ) (s : Pattern) (j : Fin 51) (i : Fin 5) (k : Fin 3) :
    (dirs m s j.val i k : ZMod P) = tests m s centers points (order j) i k := by
  have hj : code (order j).val = j.val := (valid j).2
  have hp : ((P-1 : ℕ) : ZMod P) = -1 := by
    rw [Nat.cast_sub (by decide : 1 ≤ P)]
    rw [ZMod.natCast_self,Nat.cast_one,zero_sub]
  simp only [dirs,tests,power,points,centers,hj,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,
    cast_sub,Int.cast_natCast]
  split <;> simp only [hp,Nat.cast_one]

lemma numeric_eq (m : ℕ) (s : Pattern) :
    matrix (numeric m s) = (certificate (tests m s centers points)).submatrix order order := by
  ext i j
  change (_ : ZMod P) = signature (tests m s centers points (order j)) (idx i.val)
  simp only [matrix,Matrix.of_apply,numeric,det3,signature,triple,Nat.cast_mul,Nat.cast_add,
    cast_sub,cast_dirs]

lemma det_transport {I J F : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Field F] (e : I ≃ J) (A : Matrix J J F) (M N : Matrix I I F)
    (he : M = A.submatrix e e) (h : M * N = 1) : A.det ≠ 0 := by
  have d := congrArg Matrix.det h
  rw [det_mul,det_one,he,det_submatrix_equiv_self] at d
  exact left_ne_zero_of_mul_eq_one d

theorem of_matrix {F : Type} [f : Field F] (m : ℕ) (s : Pattern) (a : Direction F) (z : Tests)
    (M N : Matrix (Fin 51) (Fin 51) F)
    (he : M = (certificate (tests m s a z)).submatrix order order) (h : M * N = 1) :
    Witness m s := by
  refine ⟨F,f,a,z,?_⟩
  exact det_transport order (certificate (tests m s a z)) M N he h

theorem numeric_witness (m : ℕ) (s : Pattern) (b : Table)
    (h : ∀ i : Fin 51, verify (numeric m s) b i.val = true) : Witness m s := by
  exact of_matrix m s centers points _ (matrix b) (numeric_eq m s) (verify_sound _ _ h)
end Rigidity.Star.Packed
