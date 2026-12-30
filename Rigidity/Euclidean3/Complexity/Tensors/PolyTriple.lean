import Rigidity.Euclidean3.Complexity.Tensors.PolyTripleCode

/-! Bounded iteration with a triple of rectangular stacks. The three
sides may differ and each may vanish. Per-entry height estimates are
only needed within the declared dimensions. -/
open Polynomial
namespace Rigidity.E3.Poly
variable {m : ℕ}

noncomputable def tripleBlockBound (p q h : Polynomial ℕ) :=
  p*q + 1 + (q + 1 + p*q*(q*(C 2*(C 3*h+C 3)+1)))

noncomputable def tripleBound (p : Polynomial ℕ) (q : Fin 3 → Polynomial ℕ) (h : Polynomial ℕ) :=
  let b := fun k => tripleBlockBound p (q k) h
  b 0 + 1 + (b 0 + (b 1 + 1 + (b 1 + b 2)))

theorem encodeTriple_length_le {a s : ℕ} {d : TensorDims} {M : Triple}
    {p h : Polynomial ℕ} {q : Fin 3 → Polynomial ℕ}
    (ha : a ≤ p.eval s) (hd : ∀ k, d k ≤ (q k).eval s)
    (height : ∀ k l, l < a → ∀ i, i < d k → ∀ j, j < d k →
      ratHeight (M k l i j) ≤ h.eval s) :
    (encodeTriple a d M).length ≤ (tripleBound p q h).eval s := by
  have bound (k : Fin 3) :
      (tripleBlock a d M k).length ≤ (tripleBlockBound p (q k) h).eval s := by
    have ht : ∀ t, t < a * d k → ∀ j, j < d k →
        ratHeight (stack (d k) (M k) t j) ≤ h.eval s := by
      intro t lt j hj
      obtain ⟨hl,hi⟩ := stack_row_bounds lt
      exact height k _ hl _ hi j hj
    apply (encodeMatrix_length_le ht).trans
    simp only [tripleBlockBound,eval_mul,eval_add,eval_C,eval_one]
    have := hd k
    gcongr
  simp only [encodeTriple,join_length,tripleBound,eval_add,eval_one]
  have h₀ := bound 0
  have h₁ := bound 1
  have h₂ := bound 2
  omega

theorem ComputesDims.coord_bounds {d : Args m → TensorDims} (hd : ComputesDims d) :
    ∃ q : Fin 3 → Polynomial ℕ, ∀ x k, d x k ≤ (q k).eval (Poly.size x) := by
  choose q h using fun k => Computes.length (hd k)
  exact ⟨q,fun x k => by simpa only [unary_length] using h k x⟩

theorem ComputesTriple.recIndex {a : Args m → ℕ} {d : Args m → TensorDims} {w : Args m → Word}
    (ha : ComputesNat a) (hd : ComputesDims d) (hw : Computes w)
    (F : Args m → ℕ → Triple) (step : Args (m+2) → Triple)
    (init : ComputesTriple (fun x => F x 0)) (hs : ComputesTriple step)
    (bound : Polynomial ℕ)
    (height : ∀ x n, n ≤ (w x).length → ∀ k l, l < a x → ∀ i, i < d x k → ∀ j, j < d x k →
      ratHeight (F x n k l i j) ≤ bound.eval (size x))
    (next : ∀ x n, n < (w x).length → ∀ k l, l < a x → ∀ i, i < d x k → ∀ j, j < d x k →
      step (Fin.cons (unary n) (Fin.cons (encodeTriple (a x) (d x) (F x n)) x)) k l i j =
        F x (n+1) k l i j) :
    ComputesTriple (fun x => cutTriple (a x) (d x) (F x (w x).length)) := by
  obtain ⟨p,hp⟩ := Computes.length ha
  simp only [unary_length] at hp
  obtain ⟨q,hq⟩ := hd.coord_bounds
  have run := hw.recIndex (fun x n => encodeTriple (a x) (d x) (F x n)) (init.bits ha hd)
    (hs.bits ha.weaken.weaken hd.weaken.weaken) (tripleBound p q bound)
    (fun x n le => encodeTriple_length_le (hp x) (hq x) (height x n le))
    (by
      intro x n lt
      simp only [Fin.tail_cons]
      exact encodeTriple_congr (next x n lt))
  simpa only [cut_decodeTriple_encode] using (run.decodeTriple hd).cut ha hd

end Rigidity.E3.Poly
