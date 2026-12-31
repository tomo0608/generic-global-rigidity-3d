module

public import Mathlib.Algebra.Order.Star.Real
public import Rigidity.Euclidean3.Stress.Stress
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-! The K₅,₅ obstruction from the open super-stability theorem.
The ten quadratic evaluations are independent by a Vandermonde specialization.
A signed stress identity then kills the diagonal, and positivity kills the matrix. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V L : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n}

def homCoord {R : Type} [One R] (x : Fin 3 → R) : Option (Fin 3) → R
  | none => 1
  | some k => x k

def a : Fin 10 → Option (Fin 3) :=
  ![none,none,none,none,some 0,some 0,some 0,some 1,some 1,some 2]
def b : Fin 10 → Option (Fin 3) :=
  ![none,some 0,some 1,some 2,some 0,some 1,some 2,some 1,some 2,some 2]

def quadEval {R : Type} [CommRing R] (x : Fin n → Fin 3 → R) (f : Fin 10 → Fin n) :
    Matrix (Fin 10) (Fin 10) R :=
  .of fun k i => homCoord (x (f i)) (a k) * homCoord (x (f i)) (b k)

private def base : Fin 3 → ℕ := ![2,3,5]
private def product (k : Fin 10) := homCoord base (a k) * homCoord base (b k)

private lemma product_inj : Function.Injective product := by
  unfold Function.Injective
  decide

theorem quad_unit (hp : AlgebraicGeneric p) (f : Fin 10 → Fin n) (hf : Function.Injective f) :
    IsUnit (quadEval p f) := by
  let A := quadEval (fun i k => (MvPolynomial.X (i,k) : Four.Poly n 3)) f
  have eval (x : Config n 3) : Four.evaluate x A.det = (quadEval x f).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i k
    simp only [A,quadEval,of_apply,Matrix.map_apply,map_mul]
    cases a i <;> cases b i <;> simp [homCoord, Four.evaluate,flat]
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← eval,Four.eval_ne hp]
  let g := Function.invFun f
  let x : Config n 3 := fun u k => (base k : ℝ) ^ (g u).val
  have val (i : Fin 10) (k : Option (Fin 3)) :
      homCoord (x (f i)) k = ((homCoord base k : ℕ) : ℝ) ^ i.val := by
    cases k <;> simp [homCoord,x,g,Function.leftInverse_invFun hf i]
  have h : quadEval x f = vandermonde (fun k => (product k : ℝ)) := by
    ext k i
    simp only [quadEval,of_apply,val,vandermonde_apply,product,Nat.cast_mul,mul_pow]
  intro hz
  have z := eval x
  rw [hz,map_zero,h] at z
  apply det_vandermonde_ne_zero_iff.mpr _ z.symm
  intro i j he
  exact product_inj (Nat.cast_injective (R := ℝ) he)

def side (L : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ L then 1 else -1

theorem signed_moment (hb : bipartite G V L) (hs : Stress G V p M)
    (x y : Fin n → ℝ) (hx : M *ᵥ x = 0) (hy : M *ᵥ y = 0) :
    ∑ i ∈ V, side L i * M i i * x i * y i = 0 := by
  have pair (i j) : (side L i + side L j) * M i j * x i * y j =
      if j = i then 2 * (side L i * M i i * x i * y i) else 0 := by
    split
    · subst j; ring
    rename_i ne
    by_cases eq : M i j = 0
    · simp [eq]
    obtain ⟨hi,hj,adj⟩ := hs.support i j eq
    have he := (hb.2 i hi j hj).mp (adj.resolve_left (Ne.symm ne))
    by_cases h : j ∈ L <;> simp [side,he,h]
  have h : (∑ i, ∑ j, (side L i + side L j) * M i j * x i * y j) = 0 := by
    have term (i j) : (side L i + side L j) * M i j * x i * y j =
        (side L i * x i) * (M i j * y j) + (side L j * y j) * (M j i * x i) := by
      rw [hs.symm.apply j i]
      ring
    simp_rw [term,sum_add_distrib]
    rw [sum_comm (f := fun i j => side L j * y j * (M j i * x i))]
    simp_rw [← mul_sum]
    change (∑ i, side L i * x i * (M *ᵥ y) i) + (∑ j, side L j * y j * (M *ᵥ x) j) = 0
    simp [hx,hy]
  simp only [pair,sum_ite_eq',mem_univ,if_true,← mul_sum] at h
  rw [sum_subset (subset_univ V) (by
    intro i _ out
    have z : M i i = 0 := by_contra fun ne => out (hs.support i i ne).1
    simp [z])]
  linarith


theorem bipartite_diagonal (hb : bipartite G V L) (size : V.card = 10)
    (hp : AlgebraicGeneric p) (hs : Stress G V p M) : ∀ i, M i i = 0 := by
  let e := (equivFinOfCardEq size).symm
  let f : Fin 10 → Fin n := fun i => (e i).val
  let w : Fin 10 → ℝ := fun i => side L (f i) * M (f i) (f i)
  have ker (k : Option (Fin 3)) : M *ᵥ (fun i => homCoord (p i) k) = 0 := by
    cases k with
    | none => exact hs.constant
    | some k => exact hs.coordinate k
  have hz : quadEval p f *ᵥ w = 0 := by
    funext k
    have h := signed_moment hb hs _ _ (ker (a k)) (ker (b k))
    rw [sum_subtype V (fun i => Iff.rfl)] at h
    change (∑ i, quadEval p f k i * w i) = 0
    refine Eq.trans (Fintype.sum_equiv e _ _ ?_) h
    intro i
    simp only [quadEval,of_apply,w,f]
    ring
  have z : w = 0 := (Four.injective_ker _).mp
    (mulVec_injective_of_isUnit (quad_unit hp f (fun _ _ h => e.injective (Subtype.ext h)))) w hz
  intro i
  by_cases hi : i ∈ V
  · obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    have h := congrFun z k
    by_cases hL : i ∈ L <;> simpa [w,f,hk,side,hL] using h
  exact by_contra fun ne => hi (hs.support i i ne).1

theorem bipartite_psd_zero (hb : bipartite G V L) (size : V.card = 10)
    (hp : AlgebraicGeneric p) (hs : Stress G V p M) (pos : M.PosSemidef) : M = 0 := by
  have diag := bipartite_diagonal hb size hp hs
  ext i j
  have h := (pos.dotProduct_mulVec_zero_iff (x := Pi.single j 1)).mp (by
    rw [mulVec_single_one]
    simp [diag])
  rw [mulVec_single_one] at h
  exact congrFun h i

theorem k55_of_cgt (existence : Source.cgt210) : Source.k55 := by
  rintro n G V ⟨size,L,hb,_⟩ hg
  obtain ⟨p,hp,M,hs,pos,r⟩ := generic_psd existence (by omega) hg
  rw [bipartite_psd_zero hb size hp hs pos,Matrix.rank_zero,size] at r
  contradiction

theorem necessary_of_hendrickson_cgt (h : Source.hendrickson) (c : Source.cgt210) :
    Necessity := necessity_of_sources h (k55_of_cgt c)

end Rigidity.E3
