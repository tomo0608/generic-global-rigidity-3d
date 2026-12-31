module

public import Rigidity.Euclidean3.Stress.TwistDerivative

@[expose] public section

/-! Regularity of the explicit bipartite pair. The first seven scalar
equations kill the diagonal entries, the translation and the constant.
The last three isolate the remaining three off-diagonal entries. -/
noncomputable section
open Finset Matrix Filter Topology
namespace Rigidity.E3.Twist

set_option maxHeartbeats 1200000 in
lemma ten (a : Point 6) (v : Vec) (h : ℝ)
    (e : ∀ i, 4 * (X i ⬝ᵥ act a (X i)) + 2 * (X i ⬝ᵥ v) - h = 0)
    (f : ∀ i, Y i ⬝ᵥ act a (Y i) + Y i ⬝ᵥ v = h) :
    a = 0 ∧ v = 0 ∧ h = 0 := by
  have es := (show ∀ i, _ from e)
  have fs := (show ∀ i, _ from f)
  simp [Fin.forall_fin_succ, X,Y,act,idx,dotProduct,Fin.sum_univ_succ] at es fs
  constructor
  · funext i
    fin_cases i <;> norm_num <;> linarith! only [es,fs]
  constructor
  · funext i
    fin_cases i <;> norm_num <;> linarith! only [es,fs]
  linarith! only [es,fs]

lemma regular (u : Input) (hu : fderiv ℝ F base u = 0) : u = 0 := by
  rw [derivative] at hu
  have hx : u.1.1 = 0 := congrArg (fun z : Output => z.1.1) hu
  have hb : B u = 0 := congrArg (fun z : Output => z.1.2) hu
  have e (i) : 4 * (X i ⬝ᵥ act u.2.1 (X i)) + 2 * (X i ⬝ᵥ u.2.2.1) - u.2.2.2 = 0 := by
    have k := congrArg (fun z : Output => z.2.1 i) hu
    simp only [D,hx,Pi.zero_apply,smul_zero,zero_add,dotProduct_zero,smul_dotProduct,
      smul_eq_mul,Prod.fst_zero,Prod.snd_zero] at k
    linarith
  have f (i) : Y i ⬝ᵥ act u.2.1 (Y i) + Y i ⬝ᵥ u.2.2.1 = u.2.2.2 := by
    have k := congrArg (fun z : Output => z.2.2 i) hu
    have m := congrArg (fun b : Part => Y i ⬝ᵥ b i) hb
    simp only [D,hb,Pi.zero_apply,dotProduct_zero,Prod.snd_zero] at k
    simp only [B,Pi.zero_apply,dotProduct_add,dotProduct_zero,dotProduct_smul,smul_eq_mul] at m
    linarith
  obtain ⟨ha,hv,hh⟩ := ten _ _ _ e f
  have hy : u.1.2 = 0 := by
    funext i j
    have k := congrFun (congrFun hb i) j
    simp [B,ha,hv,act] at k
    simpa using k
  exact Prod.ext (Prod.ext hx hy) (Prod.ext ha (Prod.ext hv hh))

lemma open_at_base : map F (𝓝 base) = 𝓝 (F base) := by
  apply (smooth.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  have dim : Module.finrank ℝ Input = Module.finrank ℝ Output := by
    simp [Input,Output,Pair,Part,Config,Point,Module.finrank_prod]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr regular)

end Rigidity.E3.Twist
