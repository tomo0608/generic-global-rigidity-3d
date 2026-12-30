import Rigidity.Euclidean3.Complexity.Pencils.PolyPencilHeader

/-! Local circuit for one coefficient. The only nonzero rectangle is
edge row versus vertex-coordinate column. The two endpoint tests supply
the signs and a single offset in the original word supplies adjacency. -/
open Finset
namespace Rigidity.E3.Poly
variable {m n : ℕ}

def signedCoeff (u v i : ℕ) (s : ℤ) : Word :=
  if i = u then encodeCoeff s else if i = v then encodeCoeff (-s) else encodeCoeff 0

def endpointCoeff (u v j i : ℕ) : Word :=
  if j = u then signedCoeff u v i 1 else
  if j = v then signedCoeff u v i (-1) else encodeCoeff 0

def coeffBits (s : Word) (n : ℕ) (row : Bool) (u v : ℕ) (col : Bool) (j l k i : ℕ) : Word :=
  if row then encodeCoeff 0 else
  if col then
    if u < v then
      if k = l then
        if s[n+1+(u*n+v)]? = some true then endpointCoeff u v j i else encodeCoeff 0
      else encodeCoeff 0
    else encodeCoeff 0
  else encodeCoeff 0

variable {s : Args m → Word} {d u v j l k i : Args m → ℕ}

theorem signedCoeff_computes (hu : ComputesNat u) (hv : ComputesNat v) (hi : ComputesNat i)
    (z : ℤ) : Computes (fun x => signedCoeff (u x) (v x) (i x) z) :=
  hi.ifEq hu (const _) (hi.ifEq hv (const _) (const _))

theorem endpointCoeff_computes (hu : ComputesNat u) (hv : ComputesNat v)
    (hj : ComputesNat j) (hi : ComputesNat i) :
    Computes (fun x => endpointCoeff (u x) (v x) (j x) (i x)) :=
  hj.ifEq hu (signedCoeff_computes hu hv hi 1)
    (hj.ifEq hv (signedCoeff_computes hu hv hi (-1)) (const _))

theorem coeffBits_computes (hs : Computes s) (hd : ComputesNat d) (row : Bool)
    (hu : ComputesNat u) (hv : ComputesNat v) (col : Bool)
    (hj : ComputesNat j) (hl : ComputesNat l) (hk : ComputesNat k) (hi : ComputesNat i) :
    Computes (fun x => coeffBits (s x) (d x) row (u x) (v x) col (j x) (l x) (k x) (i x)) := by
  have addr := (hd.add (ComputesNat.const 1)).add ((hu.mul hd).add hv)
  have zero : Computes (fun _ : Args m => encodeCoeff 0) := const _
  cases row <;> cases col <;> try exact zero
  exact hu.ifLt hv (hk.ifEq hl (hs.ifSet addr (endpointCoeff_computes hu hv hj hi) zero) zero) zero

theorem signedCoeff_spec (u v i : Fin n) (ne : u ≠ v) (z : ℤ) :
    signedCoeff u v i z = encodeCoeff (z * E3.Block.sign (u,v) i) := by
  by_cases a : i = u
  · subst i; simp [signedCoeff,E3.Block.sign,ne]
  by_cases b : i = v <;> simp [signedCoeff,E3.Block.sign,a,b,Fin.val_inj,ne.symm]

theorem endpointCoeff_spec (u v j i : Fin n) (ne : u ≠ v) :
    endpointCoeff u v j i = encodeCoeff (E3.Block.sign (u,v) j * E3.Block.sign (u,v) i) := by
  unfold endpointCoeff
  rw [signedCoeff_spec u v i ne,signedCoeff_spec u v i ne]
  by_cases a : j = u
  · subst j; simp [E3.Block.sign,ne]
  by_cases b : j = v <;> simp [E3.Block.sign,a,b,Fin.val_inj,ne.symm]

open scoped Classical in
theorem encodeGraph_bit (G : Graph n) (i j : Fin n) :
    (encodeGraph G)[n+1+(i.val*n+j.val)]? = some true ↔ G.Adj i j := by
  unfold encodeGraph
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_append,List.length_replicate,List.length_singleton,Nat.add_sub_cancel_left]
  have aux (m : ℕ) (r : Fin m → Word) (l : ∀ k, (r k).length = n)
      (u : Fin m) : (List.ofFn r).flatten[u.val*n+j.val]? = (r u)[j.val]? := by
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
  rw [aux n _ (by simp) i]
  simp

theorem coeffBits_graph (G : Graph n) (u v j : Fin n) (l k : Fin 3) (i : Fin n) :
    coeffBits (encodeGraph G) n false u v true j l k i =
      encodeCoeff (E3.Block.pencil (edges G univ) (.inl (u,v)) (.inr (j,l)) k i) := by
  simp only [coeffBits,Bool.false_eq_true,if_false,if_true,E3.Block.pencil,edges,pairs,
    mem_filter,mem_product,mem_univ,true_and,encodeGraph_bit G u v,Fin.val_inj]
  by_cases lt : u < v
  · rw [if_pos (show u.val < v.val from lt),endpointCoeff_spec u v j i lt.ne]
    by_cases adj : G.Adj u v
    · have bit := (encodeGraph_bit G u v).mpr adj
      by_cases eq : k = l <;> simp [lt,eq,adj,bit]
    have bit := mt (encodeGraph_bit G u v).mp adj
    simp [lt,adj,bit]
  simp [lt,show ¬ u.val < v.val from lt]

end Rigidity.E3.Poly
