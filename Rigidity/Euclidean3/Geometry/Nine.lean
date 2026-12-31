module

public import Rigidity.Euclidean3.Covers.SpecialReverse

@[expose] public section

/-! Nine point conditions and one prescribed polar condition on
homogeneous quadrics. The specialization uses the four basis vectors
and their six pairwise sums. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {Y : Finset (Fin n)} {p : Config n 4} {i j : Fin n}

private def fstIndex : Fin 10 → Fin 4 := ![0,0,0,0,1,1,1,2,2,3]
private def sndIndex : Fin 10 → Fin 4 := ![0,1,2,3,1,2,3,2,3,3]

private def nineEval {R : Type} [CommRing R] (y : Fin 9 → Fin 4 → R) :
    Matrix (Fin 10) (Fin 10) R :=
  let z : Fin 10 → Fin 4 → R := Fin.cons (y 0 + y 1) y
  .of fun k l => z k (fstIndex l) * z k (sndIndex l)

private def sample : Fin 9 → Point 4 :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],
    ![1,0,1,0],![1,0,0,1],![0,1,1,0],![0,1,0,1],![0,0,1,1]]

set_option maxHeartbeats 800000 in
private lemma sample_unit : IsUnit (nineEval sample) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  have e : ∀ k, (nineEval sample *ᵥ x) k = (nineEval sample *ᵥ y) k := congrFun h
  simp [Fin.forall_fin_succ,mulVec,dotProduct,Fin.sum_univ_succ,nineEval,sample,
    fstIndex,sndIndex] at e
  funext k
  fin_cases k <;> linarith! only [e]

private lemma nine_unit (hp : AlgebraicGeneric p) (f : Fin 9 → Fin n)
    (hf : Function.Injective f) (s : Fin 9 → Point 4) (su : IsUnit (nineEval s)) : IsUnit (nineEval (p ∘ f)) := by
  let A := nineEval (fun i k => (MvPolynomial.X (f i,k) : Four.Poly n 4))
  have eval (x : Config n 4) : Four.evaluate x A.det = (nineEval (x ∘ f)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext k l
    cases k using Fin.cases <;> simp [A,nineEval,Four.evaluate,flat]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← eval,Four.eval_ne hp]
  let x : Config n 4 := s ∘ Function.invFun f
  have e : x ∘ f = s := funext fun i => congrArg s (Function.leftInverse_invFun hf i)
  intro hz
  have z := eval x
  rw [hz,map_zero] at z
  have t : (nineEval (x ∘ f)).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    exact Eq.mpr (congrArg (fun w => IsUnit (nineEval w)) e) su
  exact t z.symm

private lemma nine_apply (y : Fin 9 → Point 4) (A : Mat4) (k : Fin 10) :
    (nineEval y *ᵥ symTerms A) k =
      quadratic A ((Fin.cons (y 0 + y 1) y : Fin 10 → Point 4) k) := by
  let z : Point 4 := (Fin.cons (y 0 + y 1) y : Fin 10 → Point 4) k
  change (fun l => z (fstIndex l) * z (sndIndex l)) ⬝ᵥ symTerms A = quadratic A z
  simp [quadratic,mulVec,dotProduct,Fin.sum_univ_succ,fstIndex,sndIndex,symTerms]
  ring


theorem nine_skew (hp : AlgebraicGeneric p) (sz : Y.card = 9)
    (hi : i ∈ Y) (hj : j ∈ Y) (ne : i ≠ j) {M : Mat4}
    (zero : ∀ k ∈ Y, quadratic M (p k) = 0)
    (mix : p i ⬝ᵥ M *ᵥ p j + p j ⬝ᵥ M *ᵥ p i = 0) : Mᵀ = -M := by
  have h : ((Y.erase i).erase j).card = 7 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hj⟩),card_erase_of_mem hi,sz]
  let e := (equivFinOfCardEq h).symm
  let g : Fin 7 → Fin n := fun k => (e k).val
  have hg (k) : g k ≠ j ∧ g k ≠ i ∧ g k ∈ Y := by
    simpa only [g,mem_erase] using (e k).property
  let f : Fin 9 → Fin n := Fin.cons i (Fin.cons j g)
  have inj : Function.Injective f := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨k,hk⟩
      cases k using Fin.cases with
      | zero => exact ne.symm hk
      | succ k => exact (hg k).2.1 hk
    apply Fin.cons_injective_of_injective
    · rintro ⟨k,hk⟩
      exact (hg k).1 hk
    exact fun _ _ eq => e.injective (Subtype.ext eq)
  have mem (k) : f k ∈ Y := by
    cases k using Fin.cases with
    | zero => exact hi
    | succ k =>
      cases k using Fin.cases with
      | zero => exact hj
      | succ k => exact (hg k).2.2
  apply symTerms_zero
  apply mulVec_injective_of_isUnit (nine_unit hp f inj sample sample_unit)
  rw [mulVec_zero]
  funext k
  rw [nine_apply]
  cases k using Fin.cases with
  | zero =>
    change quadratic M (p i + p j) = 0
    simp only [quadratic,add_dotProduct,mulVec_add,dotProduct_add]
    have a := zero i hi
    have b := zero j hj
    unfold quadratic at a b
    linarith
  | succ k => exact zero _ (mem k)

end Rigidity.E3
