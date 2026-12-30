import Rigidity.Euclidean3.LocalRigidity.Matroids
import Mathlib.Computability.TMComputable

/-! DBT Theorem 3.2, as a uniform bit-string problem. The unary size prefix
is followed by n² adjacency bits in row order. The output is a unary rank.
Both lengths are polynomial in the usual explicit graph input size. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3

def bitEncoding : Computability.FinEncoding (List Bool) where
  Γ := Bool
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstance

def encodeGraph {n} (G : Graph n) : List Bool :=
  List.replicate n true ++ [false] ++
    (List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)).flatten

def Source.dbt32 : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime bitEncoding bitEncoding f) ∧
    ∀ {n} (G : Graph n), f (encodeGraph G) = List.replicate (rank G univ) true

theorem encodeGraph_length {n} (G : Graph n) :
    (encodeGraph G).length = n + 1 + n * n := by
  simp [encodeGraph,List.length_flatten,List.map_ofFn,List.ofFn_const,Function.comp_def,List.sum_replicate]; omega

theorem encodeGraph_injective {n} : Function.Injective (encodeGraph (n := n)) := by
  intro G H h
  have e : ∀ (i j : Fin n), (encodeGraph G)[n + 1 + (i.val * n + j.val)]? =
      (encodeGraph H)[n + 1 + (i.val * n + j.val)]? := by rw [h]; simp
  have read (A : Graph n) (i j : Fin n) :
      (encodeGraph A)[n + 1 + (i.val * n + j.val)]? = some (decide (A.Adj i j)) := by
    unfold encodeGraph
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_append,List.length_replicate,List.length_singleton,Nat.add_sub_cancel_left]
    generalize eq : (fun i => List.ofFn fun j => decide (A.Adj i j)) = rows
    have len (k) : (rows k).length = n := by rw [← eq]; simp
    have aux (m : ℕ) (r : Fin m → List Bool) (l : ∀ k, (r k).length = n)
        (u : Fin m) : (List.ofFn r).flatten[u.val * n + j.val]? = (r u)[j.val]? := by
      induction m with
      | zero => exact Fin.elim0 u
      | succ m ih =>
        rw [List.ofFn_succ,List.flatten_cons]
        cases u using Fin.cases with
        | zero =>
          simp only [Fin.val_zero,zero_mul,zero_add]
          rw [List.getElem?_append_left (by rw [l]; exact j.isLt)]
        | succ u =>
          rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right (by rw [l]; omega),l]
          rw [show u.val * n + n + j.val - n = u.val * n + j.val by omega]
          exact ih _ (fun k => l k.succ) u
    rw [aux n rows len i,← eq]
    simp
  ext i j
  simpa [read] using e i j

end Rigidity.E3
