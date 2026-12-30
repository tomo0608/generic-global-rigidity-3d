import Rigidity.Euclidean3.Complexity.Pencils.PolyPencilNat

/-! Count the leading ones. Once the separator is reached the accumulator
stops growing, including on inputs with arbitrary trailing bits. -/
open Finset
namespace Rigidity.E3.Poly
variable {m n : ℕ}
open Polynomial

def scan (u v : Word) : Word := if u[v.length]? = some true then true :: v else v

def dimension (u : Word) : ℕ := ((scan u)^[u.length] []).length

theorem scan_le (u : Word) (i : ℕ) : ((scan u)^[i] []).length ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',scan]
    split
    · rw [List.length_cons]; omega
    omega

theorem Computes.dimension {u : Args m → Word} (hu : Computes u) :
    ComputesNat (fun x => Poly.dimension (u x)) := by
  obtain ⟨p,hp⟩ := hu.length
  have acc := proj (0 : Fin (m+1))
  have step : Computes (fun z : Args (m+1) => scan (u (Fin.tail z)) (z 0)) :=
    hu.weaken.ifSet acc.natLength (acc.prefix true) acc
  have h : Computes (fun x => (scan (u x))^[(u x).length] []) := by
    have run := (const []).iterate hu step p
    simp only [Fin.tail_cons,Fin.cons_zero] at run
    exact run (fun x i hi => (scan_le (u x) i).trans (hi.trans (hp x)))
  exact h.natLength

theorem dimension_header (n : ℕ) (u : Word) : dimension (header n ++ u) = n := by
  let w := header n ++ u
  have one (i : ℕ) (il : i < n) : w[i]? = some true := by
    unfold w header unary
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simpa),
      List.getElem?_replicate,if_pos il]
  have stop : w[n]? = some false := by
    unfold w header unary
    rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
    simp
  have len (i : ℕ) : ((scan w)^[i] []).length = min i n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',scan,ih]
      by_cases hi : i < n
      · rw [min_eq_left hi.le,one i hi,if_pos rfl,List.length_cons,ih]
        omega
      rw [min_eq_right (by omega),stop,if_neg (by decide),ih]
      omega
  exact (len w.length).trans (min_eq_right (by simp [w]; omega))

theorem encodePencil_dimension (B : E3.Block.Pencil n) : dimension (encodePencil B) = n :=
  dimension_header _ _

theorem encodePencil_size_eq {B : E3.Block.Pencil n} {D : E3.Block.Pencil m}
    (h : encodePencil B = encodePencil D) : n = m := by
  simpa only [encodePencil_dimension] using congrArg dimension h

theorem encodeGraph_dimension (G : Graph n) : dimension (encodeGraph G) = n :=
  dimension_header _ _

end Rigidity.E3.Poly
