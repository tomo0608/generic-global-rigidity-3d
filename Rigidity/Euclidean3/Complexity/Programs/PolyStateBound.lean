import Rigidity.Euclidean3.Complexity.Programs.PolyStateBranch

/-! One polynomial bounds the level, each dimension and the bit heights
of all active rationals. It induces a polynomial on serialized length
even if the dimensions change at every step. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

noncomputable def stateBound (p h : Polynomial ℕ) : Polynomial ℕ :=
  let t := C 5 * h + C 2
  h+1 + (h + (t+1 + (t + tripleBound p (fun _ => h) h)))

theorem encodeState_length_le {a s : ℕ} {x : State} {p h : Polynomial ℕ}
    (ha : a ≤ p.eval s) (hl : x.level ≤ h.eval s)
    (hd : ∀ k, x.dims k ≤ h.eval s)
    (height : ∀ k l, l < a → ∀ i, i < x.dims k → ∀ j, j < x.dims k →
      ratHeight (x.data k l i j) ≤ h.eval s) :
    (encodeState a x).length ≤ (stateBound p h).eval s := by
  have table := encodeTriple_length_le (q := fun _ => h) ha hd height
  have dims : (encodeDims x.dims).length ≤ 5*h.eval s + 2 := by
    rw [encodeDims_length]
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hd 2
    omega
  simp only [encodeState,join_length,unary_length,stateBound,eval_add,eval_one,eval_C,eval_mul]
  omega

theorem ComputesState.height {F : Args m → State} {a : Args m → ℕ}
    (hf : ComputesState F) (ha : ComputesNat a) :
    ∃ p : Polynomial ℕ, ∀ x, (F x).level ≤ p.eval (size x) ∧
      (∀ k, (F x).dims k ≤ p.eval (size x)) ∧
      ∀ k l, l < a x → ∀ i, i < (F x).dims k → ∀ j, j < (F x).dims k →
        ratHeight ((F x).data k l i j) ≤ p.eval (size x) := by
  obtain ⟨p,hp⟩ := hf.level.length
  obtain ⟨q,hq⟩ := hf.dims.coord_bounds
  obtain ⟨r,hr⟩ := hf.data.height ha hf.dims
  refine ⟨p+(∑ k, q k)+r,?_⟩
  intro x
  simp only [eval_add,eval_finset_sum]
  refine ⟨?_,?_,?_⟩
  · have := hp x
    omega
  · intro k
    have le := (hq x k).trans (Finset.single_le_sum (f := fun k => (q k).eval (size x))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    exact le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  intro k l hl i hi j hj
  exact (hr x k l hl i hi j hj).trans (Nat.le_add_left _ _)

end Rigidity.E3.Poly
