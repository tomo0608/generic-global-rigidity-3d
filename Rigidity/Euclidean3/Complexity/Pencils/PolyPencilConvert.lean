import Rigidity.Euclidean3.Complexity.Pencils.PolyPencilEntry

/-! A uniform converter on arbitrary bit strings. No graph or matrix
object is constructed by the program. All loops use unary counters. -/
open Finset
namespace Rigidity.E3.Poly
variable {m n : ℕ}

def convertBody (s : Word) (n : ℕ) : Word :=
  enumIx n fun row u v => enumIx n fun col j l =>
    enumerate 3 fun k => enumerate n fun i => coeffBits s n row u v col j l k i

def convert (s : Word) : Word := header (dimension s) ++ convertBody s (dimension s)

theorem convertBody_computes {s : Args m → Word} {d : Args m → ℕ}
    (hs : Computes s) (hd : ComputesNat d) :
    Computes (fun x => convertBody (s x) (d x)) := by
  unfold convertBody
  apply hd.enumIx
  intro row
  apply hd.weaken.weaken.enumIx
  intro col
  apply (ComputesNat.const 3).enumerate
  apply hd.weaken.weaken.weaken.weaken.weaken.enumerate
  exact coeffBits_computes hs.weaken.weaken.weaken.weaken.weaken.weaken
    hd.weaken.weaken.weaken.weaken.weaken.weaken row
    (proj _).natLength (proj _).natLength col (proj _).natLength (proj _).natLength
    (proj _).natLength (proj _).natLength

theorem Computes.toPencil {s : Args m → Word} (hs : Computes s) :
    Computes (fun x => convert (s x)) :=
  (Computes.append hs.dimension (const [false])).append (convertBody_computes hs hs.dimension)

theorem converts : Computes (fun x : Args 1 => convert (x 0)) := (proj 0).toPencil

theorem convert_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding convert) :=
  converts.unary

end Rigidity.E3.Poly
