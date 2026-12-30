import Rigidity.Euclidean3.Complexity.Pencils.PolyNormalize
import Rigidity.Euclidean3.Complexity.Pencils.PolyPowerDefs

/-! Flat representation of the homogeneous square system. Its vertices
are ordered as outputs, internal states, and inputs. The internal
transition is the negative of the leading coefficient block. -/
namespace Rigidity.E3.Poly

def squareSize (r c : ℕ) (B : Table) : ℕ :=
  let t := prefixRank B c r
  (r-t) + (t + (c-t))

def squareBlock (m t : ℕ) (U : Table) : Table :=
  fun i j => if j < m then 0 else
    if i < m then U (t+i) (j-m) else
    if i-m < t then (if j-m < t then -U (i-m) (j-m) else U (i-m) (j-m)) else 0

def squareTriple (r c : ℕ) (B : Table) (A : Triple) : Triple :=
  let t := prefixRank B c r
  fun k l => squareBlock (r-t) t (normalizeTriple r c B A k l)

variable {b : ℕ} {r c m t i j : Args b → ℕ} {B : Args b → Table} {A : Args b → Triple}

theorem computes_squareSize (hr : ComputesNat r) (hc : ComputesNat c) (hb : ComputesTable B) :
    ComputesNat (fun x => squareSize (r x) (c x) (B x)) := by
  have ht := computes_prefixRank hb hc hr
  exact (hr.sub ht).add (ht.add (hc.sub ht))

theorem computes_squareBlock_entry (hm : ComputesNat m) (ht : ComputesNat t)
    (hb : ComputesTable B) (hi : ComputesNat i) (hj : ComputesNat j) :
    ComputesRat (fun x => squareBlock (m x) (t x) (B x) (i x) (j x)) := by
  have core := hb.get (hi.sub hm) (hj.sub hm)
  exact hj.iteLtRat hm (.const 0)
    (hi.iteLtRat hm (hb.get (ht.add hi) (hj.sub hm))
      ((hi.sub hm).iteLtRat ht ((hj.sub hm).iteLtRat ht core.neg core) (.const 0)))

theorem computes_squareBlock (hm : ComputesNat m) (ht : ComputesNat t) (hb : ComputesTable B) :
    ComputesTable (fun x => squareBlock (m x) (t x) (B x)) :=
  computes_squareBlock_entry hm.weaken.weaken ht.weaken.weaken hb.weaken.weaken
    (proj _).natLength (proj _).natLength

theorem computes_squareTriple (hr : ComputesNat r) (hc : ComputesNat c)
    (hb : ComputesTable B) (hA : ComputesTriple A) :
    ComputesTriple (fun x => squareTriple (r x) (c x) (B x) (A x)) := by
  have ht := computes_prefixRank hb hc hr
  intro k
  exact computes_squareBlock (hr.sub ht).weaken ht.weaken
    (B := fun z : Args (b+1) => normalizeTriple (r (Fin.tail z)) (c (Fin.tail z))
      (B (Fin.tail z)) (A (Fin.tail z)) k (z 0).length)
    (computes_normalizeTriple hr hc hb hA k)

end Rigidity.E3.Poly
