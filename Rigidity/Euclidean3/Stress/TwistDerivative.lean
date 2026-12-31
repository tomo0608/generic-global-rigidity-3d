module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Rigidity.Euclidean3.Stress.Twist

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
namespace Rigidity.E3.Twist

lemma ddot {f g : ℝ → Vec} {u v : Vec}
    (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (u ⬝ᵥ g 0 + f 0 ⬝ᵥ v) 0 := by
  unfold dotProduct
  rw [← sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i t => f t i * g t i)
    fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

lemma dn {f : ℝ → Vec} {u : Vec} (hf : HasDerivAt f u 0) :
    HasDerivAt (fun t => N (f t)) (2 * (f 0 ⬝ᵥ u)) 0 := by
  simpa [N, dotProduct_comm u (f 0),two_mul] using! ddot hf hf

lemma da {f : ℝ → Vec} {u : Vec} (a : Point 6) (hf : HasDerivAt f u 0) :
    HasDerivAt (fun t => A (t • a) (f t)) ((2:ℝ) • u + act a (f 0)) 0 := by
  refine (hf.const_smul (2:ℝ)).add (hasDerivAt_pi.mpr fun i => ?_)
  let b : Vec := fun j => a (idx i j)
  have db : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const b
  simpa only [zero_smul,zero_dotProduct,add_zero] using! ddot db hf

def B (u : Input) (i : Fin 5) := (2:ℝ) • u.1.2 i + act u.2.1 (Y i) + u.2.2.1
def D (u : Input) : Output :=
  ((u.1.1,B u),
    (fun i => 2 * ((2:ℝ) • X i ⬝ᵥ ((2:ℝ) • u.1.1 i + act u.2.1 (X i))) -
       2 * (X i ⬝ᵥ u.1.1 i) + 2 * (X i ⬝ᵥ u.2.2.1) - u.2.2.2),
    (fun i => 2 * (Y i ⬝ᵥ u.1.2 i) - 2 * ((2:ℝ) • Y i ⬝ᵥ B u i) + u.2.2.2))

lemma derivative (u : Input) : fderiv ℝ F base u = D u := by
  let l := fun t : ℝ => base + t • u
  have dl : HasDerivAt l u 0 := by
    simpa [l] using! ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add base
  have h : HasFDerivAt F (fderiv ℝ F base) (l 0) := by
    simp only [l,zero_smul,add_zero]
    exact (smooth.hasStrictFDerivAt one_ne_zero).hasFDerivAt
  apply (h.comp_hasDerivAt 0 dl).unique
  have dx : HasDerivAt (fun t : ℝ => X + t • u.1.1) u.1.1 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const u.1.1).const_add X
  have dy : HasDerivAt (fun t : ℝ => Y + t • u.1.2) u.1.2 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const u.1.2).const_add Y
  have dv : HasDerivAt (fun t : ℝ => t • u.2.2.1) u.2.2.1 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const u.2.2.1
  have dh : HasDerivAt (fun t : ℝ => 3 + t • u.2.2.2) u.2.2.2 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const u.2.2.2).const_add (3:ℝ)
  have db (i : Fin 5) : HasDerivAt (fun t : ℝ =>
      A (t • u.2.1) ((Y + t • u.1.2) i) + t • u.2.2.1) (B u i) 0 := by
    simpa only [B,zero_smul,add_zero] using! (da u.2.1 (hasDerivAt_pi.mp dy i)).add dv
  simp only [Function.comp_def,l,base,F,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    zero_add,D]
  refine (dx.prodMk (hasDerivAt_pi.mpr db)).prodMk
    ((hasDerivAt_pi.mpr fun i => ?_).prodMk (hasDerivAt_pi.mpr fun i => ?_))
  · have d := hasDerivAt_pi.mp dx i
    simpa only [zero_smul,add_zero,A0,dotProduct_zero,zero_add] using!
      (((dn (da u.2.1 d)).sub (dn d)).add ((ddot d dv).const_mul 2)).sub dh
  · simpa only [zero_smul,add_zero,A0] using!
      ((dn (hasDerivAt_pi.mp dy i)).sub (dn (db i))).add dh

end Rigidity.E3.Twist
