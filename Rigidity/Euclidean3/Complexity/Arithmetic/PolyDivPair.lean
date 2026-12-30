import Rigidity.Euclidean3.Complexity.Arithmetic.PolyBinary
import Rigidity.Euclidean3.Complexity.Pencils.PolyPencilHeader

/-! Two binary registers can be kept in a single accumulator. The header
records the first *bit length*, so the encoding is linear in the sizes
of both words. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ} {u v : Args m → Word}

def joinWords (u v : Word) : Word := header u.length ++ (u ++ v)

def leftWord (w : Word) : Word := (w.drop (dimension w + 1)).take (dimension w)

def rightWord (w : Word) : Word := (w.drop (dimension w + 1)).drop (dimension w)

@[simp] theorem left_join (u v : Word) : leftWord (joinWords u v) = u := by
  rw [leftWord,joinWords,dimension_header,List.drop_left' (header_length _),List.take_left]

@[simp] theorem right_join (u v : Word) : rightWord (joinWords u v) = v := by
  rw [rightWord,joinWords,dimension_header,List.drop_left' (header_length _),List.drop_left]

@[simp] theorem join_length (u v : Word) :
    (joinWords u v).length = u.length + 1 + (u.length + v.length) := by simp [joinWords]

theorem Computes.joinWords (hu : Computes u) (hv : Computes v) :
    Computes (fun x => Poly.joinWords (u x) (v x)) :=
  (hu.unaryLength.append (const [false])).append (hu.append hv)

theorem Computes.leftWord (hu : Computes u) : Computes (fun x => Poly.leftWord (u x)) := by
  have len : Computes (fun x => Poly.unary (Poly.dimension (u x))) := hu.dimension
  apply ((hu.drop (len.prefix false)).take len).congr
  simp [Poly.leftWord]

theorem Computes.rightWord (hu : Computes u) : Computes (fun x => Poly.rightWord (u x)) := by
  have len : Computes (fun x => Poly.unary (Poly.dimension (u x))) := hu.dimension
  apply ((hu.drop (len.prefix false)).drop len).congr
  simp [Poly.rightWord]

namespace Binary

def registers (a b : ℕ) : Word := joinWords a.bits b.bits

def fstNat (w : Word) : ℕ := value (leftWord w)

def sndNat (w : Word) : ℕ := value (rightWord w)

@[simp] theorem fst_registers (a b : ℕ) : fstNat (registers a b) = a := by
  simp [registers,fstNat]

@[simp] theorem snd_registers (a b : ℕ) : sndNat (registers a b) = b := by
  simp [registers,sndNat]

theorem registers_bound {a b n : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    (registers a b).length ≤ n + 1 + (n+n) := by
  rw [registers,join_length]
  have x := bits_length_le ha
  have y := bits_length_le hb
  omega

theorem registers_computes {f g : Args m → ℕ} (hf : ComputesBin f) (hg : ComputesBin g) :
    Computes (fun x => registers (f x) (g x)) := hf.bits.joinWords hg.bits

theorem fst_computes (hu : Computes u) : ComputesBin (fun x => fstNat (u x)) :=
  hu.leftWord.binValue

theorem snd_computes (hu : Computes u) : ComputesBin (fun x => sndNat (u x)) :=
  hu.rightWord.binValue

end Binary
end Rigidity.E3.Poly
