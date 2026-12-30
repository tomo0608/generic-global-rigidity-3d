import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicGrid
import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicParam
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! Three integer parameters suffice. The cyclotomic field is used only
to prove existence of a high-rank grid point. -/
noncomputable section
open Finset Matrix MvPolynomial IsCyclotomicExtension
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {d : ℕ}
  (B : Matrix ι κ ℚ) (A : α → Matrix ι κ ℚ) (M : α → Matrix (Fin d) (Fin d) ℚ)

def thirdBound (d c : ℕ) := d * (d + (d + 2*d*d)) * (c*d)

def rankScore (x : Bool → ℕ) (z : ℕ) :=
  (blow B A (paramCandidate M x (z : ℚ))).rank

def rationalSelect : α → Matrix (Fin d) (Fin d) ℚ :=
  let q := search3 (rankScore B A M) (d * (Fintype.card κ * d)) (thirdBound d (Fintype.card κ))
  paramCandidate M q.1 (q.2 : ℚ)

omit [Fintype ι] [Fintype κ] [Fintype α] in
lemma eval_paramCandidate (x : Bool → ℕ) (z : ℚ) (l : α) :
    (paramCandidate M x (X () : MvPolynomial Unit ℚ) l).map (eval fun _ => z) =
      paramCandidate M x z l := by
  have e : ⇑(aeval (fun _ : Unit => z) : MvPolynomial Unit ℚ →ₐ[ℚ] ℚ) =
      ⇑(eval (fun _ : Unit => z)) := congrArg DFunLike.coe (coe_aeval_eq_eval _)
  rw [← e,map_paramCandidate,aeval_X]

theorem rationalSelect_spec [NeZero d] :
    ∃ r, (blow B A M).rank ≤ d * r ∧ d * r ≤ (blow B A (rationalSelect B A M)).rank := by
  let K := CyclotomicField ⟨d,NeZero.pos d⟩ ℚ
  let h := algebraMap ℚ K
  let ζ := zeta ⟨d,NeZero.pos d⟩ ℚ K
  have hz : IsPrimitiveRoot ζ d := zeta_spec ⟨d,NeZero.pos d⟩ ℚ K
  letI : NeZero ζ := ⟨hz.ne_zero (NeZero.ne d)⟩
  obtain ⟨x,b,le,r,eq⟩ := round_one (B.map h) (fun i => (A i).map h) (fun i => (M i).map h) hz
  obtain ⟨z,bz,hz'⟩ := rootBlow_grid B A (paramCandidate M x (X () : MvPolynomial Unit ℚ))
    ζ (paramCandidate_deg M x)
  simp only [aeval_paramCandidate M x hz,eval_paramCandidate] at hz'
  refine ⟨r,?_,?_⟩
  · rw [← rank_rat_map K,blow_map,← eq]
    exact le
  rw [← eq]
  exact hz'.trans (search3_max (rankScore B A M) _ (thirdBound d (Fintype.card κ)) x z b bz)

end Rigidity.E3.PC
