import Rigidity.Euclidean3.Complexity.Tensors.PolySplit
import Rigidity.Euclidean3.Complexity.Tensors.PolyRoundBlock
import Rigidity.Euclidean3.Complexity.Tensors.PolyTriple
import Rigidity.Euclidean3.Complexity.Tensors.PolyPad
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open Function

def roundAxis (r c a : ℕ) (d : TensorDims) (B : Table) (A : Triple) (k : Fin 3)
    (M : Triple) : Triple :=
  update M k (roundTables (r * restSize d k) (c * restSize d k) a (d k)
    (splitTableBase d k a B A M) (splitTableCoeff d k A) (M k))

/-- One full pass replaces every entry, including on axes that already divide the rank. -/
def axisPass (r c a : ℕ) (d : TensorDims) (B : Table) (A M : Triple) : Triple :=
  let f := roundAxis r c a d B A
  f 2 (f 1 (f 0 M))

section
variable {a : ℕ} {d : TensorDims} {B : Table} {A M : Triple}

theorem roundAxis_spec (k : Fin 3) (hk : 0 < d k) :
    ∃ t, tensorScore r c a d B A M ≤ d k*t ∧
      d k*t ≤ tensorScore r c a d B A (roundAxis r c a d B A k M) := by
  have e := splitScore r c a d k B A M (M k)
  rw [update_eq_self] at e
  rw [e,roundAxis,splitScore]
  exact roundTables_spec hk

theorem roundAxis_bound (k : Fin 3) (l i j : ℕ) :
    ∃ z : ℕ, z ≤ c * tensorSize d ∧ roundAxis r c a d B A k M k l i j = z := by
  rw [roundAxis,update_self,← restSize_mul d k,← mul_assoc]
  exact roundTables_bound _ _ _

theorem axisPass_bound (k : Fin 3) (l i j : ℕ) :
    ∃ z : ℕ, z ≤ c * tensorSize d ∧ axisPass r c a d B A M k l i j = z := by
  unfold axisPass
  fin_cases k
  · rw [roundAxis,update_of_ne (by decide),roundAxis,update_of_ne (by decide)]
    exact roundAxis_bound _ _ _ _
  · rw [roundAxis,update_of_ne (by decide)]
    exact roundAxis_bound _ _ _ _
  exact roundAxis_bound _ _ _ _

theorem axisPass_spec (pos : ∀ k, 0 < d k)
    (cop : Pairwise fun i j => Nat.Coprime (d i) (d j)) :
    tensorScore r c a d B A M < tensorScore r c a d B A (axisPass r c a d B A M) ∨
    (tensorScore r c a d B A M = tensorScore r c a d B A (axisPass r c a d B A M) ∧
      tensorSize d ∣ tensorScore r c a d B A M) := by
  let f := roundAxis r c a d B A
  obtain ⟨x,hx,kx⟩ := roundAxis_spec (r := r) (c := c) (a := a) (B := B) (A := A)
    (M := M) 0 (pos 0)
  obtain ⟨y,hy,ky⟩ := roundAxis_spec (r := r) (c := c) (a := a) (B := B) (A := A)
    (M := f 0 M) 1 (pos 1)
  obtain ⟨z,hz,kz⟩ := roundAxis_spec (r := r) (c := c) (a := a) (B := B) (A := A)
    (M := f 1 (f 0 M)) 2 (pos 2)
  dsimp only [axisPass,f] at *
  by_cases h : tensorScore r c a d B A M < tensorScore r c a d B A (f 2 (f 1 (f 0 M)))
  · exact .inl h
  unfold f at h
  refine .inr ⟨by omega,?_⟩
  rw [tensorSize_card]
  apply PC.all_dvd cop
  intro k
  fin_cases k
  · exact ⟨x,by change _ = d 0*x; omega⟩
  · exact ⟨y,by change _ = d 1*y; omega⟩
  exact ⟨z,by change _ = d 2*z; omega⟩

end


variable {r' c' a : Args m → ℕ} {D : Args m → TensorDims}
    {B : Args m → Table} {A M : Args m → Triple}

theorem computes_roundAxis (k : Fin 3) (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesDims D) (hb : ComputesTable B)
    (hA : ComputesTriple A) (hM : ComputesTriple M) :
    ComputesTriple (fun x => roundAxis (r' x) (c' x) (a x) (D x) (B x) (A x) k (M x)) := by
  intro j
  by_cases e : j = k
  · subst j
    simp only [roundAxis,update_self]
    exact computes_roundTables (hr.mul (hd.restSize k)) (hc.mul (hd.restSize k)) ha (hd k)
      (computes_splitTableBase k ha hd hb hA hM) (computes_splitTableCoeff k hd hA) (hM k)
  simpa only [roundAxis,update_of_ne e] using hM j

theorem computes_axisPass (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesDims D) (hb : ComputesTable B)
    (hA : ComputesTriple A) (hM : ComputesTriple M) :
    ComputesTriple (fun x => axisPass (r' x) (c' x) (a x) (D x) (B x) (A x) (M x)) :=
  computes_roundAxis 2 hr hc ha hd hb hA (computes_roundAxis 1 hr hc ha hd hb hA
    (computes_roundAxis 0 hr hc ha hd hb hA hM))

end Rigidity.E3.Poly
