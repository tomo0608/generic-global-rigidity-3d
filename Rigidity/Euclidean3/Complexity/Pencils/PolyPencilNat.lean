import Rigidity.Euclidean3.Complexity.Pencils.PolyPencilCode

/-! Unary natural arithmetic, bit lookup and enumeration over pairs. -/
open Finset
namespace Rigidity.E3.Poly
variable {m n : ℕ}

def ComputesNat (f : Args m → ℕ) : Prop := Computes (fun x => unary (f x))

variable {f g : Args m → ℕ} {u y z : Args m → Word}

theorem ComputesNat.const (n : ℕ) : ComputesNat (fun _ : Args m => n) := Poly.const _

theorem Computes.natLength (hu : Computes u) : ComputesNat (fun x => (u x).length) :=
  hu.unaryLength

theorem ComputesNat.weaken (hf : ComputesNat f) :
    ComputesNat (fun x : Args (m+1) => f (Fin.tail x)) :=
  Computes.weaken hf

theorem ComputesNat.add (hf : ComputesNat f) (hg : ComputesNat g) :
    ComputesNat (fun x => f x + g x) := by
  apply (Computes.append hf hg).congr
  intro x
  exact List.replicate_append_replicate

theorem ComputesNat.mul (hf : ComputesNat f) (hg : ComputesNat g) :
    ComputesNat (fun x => f x * g x) := by
  apply (Computes.unaryMul hf hg).congr
  intro x
  rw [unary_length,unary_length]
  rfl

theorem ComputesNat.ifEq (hf : ComputesNat f) (hg : ComputesNat g)
    (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if f x = g x then y x else z x) := by
  apply (Computes.ifEq hf hg hy hz).congr
  intro x
  have eq : unary (f x) = unary (g x) ↔ f x = g x :=
    ⟨fun e => by simpa using congrArg List.length e,congrArg _⟩
  simp only [eq]

theorem ComputesNat.ifLt (hf : ComputesNat f) (hg : ComputesNat g)
    (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if f x < g x then y x else z x) := by
  apply ((Computes.drop hg hf).ifEmpty hz hy).congr
  intro x
  simp only [List.drop_eq_nil_iff,unary_length]
  split <;> split <;> first | rfl | omega

theorem Computes.ifSet (hu : Computes u) (hf : ComputesNat f)
    (hy : Computes y) (hz : Computes z) :
    Computes (fun x => if (u x)[f x]? = some true then y x else z x) := by
  apply ((hu.drop hf).ifHeadEq (const [true]) hy hz).congr
  intro x
  simp only [List.head?_drop,unary_length,List.head?_cons]

def enumerate (n : ℕ) (p : ℕ → Word) := (List.range n).flatMap p

def enumIx (n : ℕ) (p : Bool → ℕ → ℕ → Word) :=
  enumerate n (fun i => enumerate n (p false i)) ++
  enumerate n (fun i => enumerate 3 (p true i))

theorem ComputesNat.enumerate (hf : ComputesNat f) (p : Args m → ℕ → Word)
    (h : Computes (fun z : Args (m+1) => p (Fin.tail z) (z 0).length)) :
    Computes (fun x => Poly.enumerate (f x) (p x)) := by
  apply (Computes.flatMapRange hf h).congr
  intro x
  simp only [Poly.enumerate,unary_length,Fin.tail_cons,Fin.cons_zero,List.length_replicate]

theorem ComputesNat.enumIx (hf : ComputesNat f) (p : Args m → Bool → ℕ → ℕ → Word)
    (h : ∀ b, Computes (fun z : Args (m+2) =>
      p (Fin.tail (Fin.tail z)) b (z (Fin.succ 0)).length (z 0).length)) :
    Computes (fun x => Poly.enumIx (f x) (p x)) := by
  unfold Poly.enumIx
  apply Computes.append
  · apply hf.enumerate
    exact hf.weaken.enumerate _ (h false)
  apply hf.enumerate
  exact (ComputesNat.const 3).enumerate _ (h true)

end Rigidity.E3.Poly
