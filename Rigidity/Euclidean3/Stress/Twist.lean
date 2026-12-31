module

public import Rigidity.Euclidean3.Stress.Stress
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! Two equivalent realizations of a complete bipartite graph. Write the
first as (x, A y + v) and the second as (A x, y), with A symmetric.
The mixed terms cancel and only two sets of scalar equations remain. -/
noncomputable section
open Finset Matrix Filter Topology
namespace Rigidity.E3.Twist
abbrev Vec := Point 3
abbrev Part := Config 5 3
abbrev Pair := Part × Part
abbrev Input := Pair × Point 6 × Vec × ℝ
abbrev Output := Pair × Point 5 × Point 5

def idx : Fin 3 → Fin 3 → Fin 6 := ![![0,3,4], ![3,1,5], ![4,5,2]]
def act (a : Point 6) (x : Vec) : Vec := fun i => (fun j => a (idx i j)) ⬝ᵥ x
def A (a : Point 6) (x : Vec) := (2:ℝ) • x + act a x
def N (x : Vec) := x ⬝ᵥ x
def F (z : Input) : Output :=
  let (⟨x,y⟩,a,v,h) := z
  ((x, fun i => A a (y i) + v),
    (fun i => N (A a (x i)) - N (x i) + 2 * (x i ⬝ᵥ v) - h),
    (fun i => N (y i) - N (A a (y i) + v) + h))

lemma ev {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Input → Fin m → E} (hf : ContDiff ℝ 1 f) (i : Fin m) :
    ContDiff ℝ 1 (fun z => f z i) := (contDiff_pi.mp hf) i

lemma dot {f g : Input → Vec} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun z => f z ⬝ᵥ g z) :=
  ContDiff.sum (f := fun i z => f z i * g z i) fun i _ => (ev hf i).mul (ev hg i)

lemma twist {f : Input → Vec} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun z => A z.2.1 (f z)) := by
  refine ((contDiff_const (c := (2 : ℝ))).smul hf).add (contDiff_pi.mpr fun i => ?_)
  exact dot (contDiff_pi.mpr fun j => ev contDiff_id.snd.fst (idx i j)) hf

lemma smooth : ContDiff ℝ 1 F := by
  have dx (i : Fin 5) := ev (show ContDiff ℝ 1 (fun z : Input => z.1.1) from contDiff_id.fst.fst) i
  have dy (i : Fin 5) := ev (show ContDiff ℝ 1 (fun z : Input => z.1.2) from contDiff_id.fst.snd) i
  have db (i) := (twist (dy i)).add contDiff_id.snd.snd.fst
  refine (contDiff_id.fst.fst.prodMk (contDiff_pi.mpr db)).prodMk
    ((contDiff_pi.mpr fun i => ?_).prodMk (contDiff_pi.mpr fun i => ?_))
  · exact (((dot (twist (dx i)) (twist (dx i))).sub (dot (dx i) (dx i))).add
      (contDiff_const.mul (dot (dx i) contDiff_id.snd.snd.fst))).sub contDiff_id.snd.snd.snd
  · exact ((dot (dy i) (dy i)).sub (dot (db i) (db i))).add contDiff_id.snd.snd.snd

lemma adj (a : Point 6) (x y : Vec) : A a x ⬝ᵥ y = x ⬝ᵥ A a y := by
  simp [A, act, idx, dotProduct, Fin.sum_univ_succ]
  ring

lemma same (z : Input) (hz : (F z).2 = 0) (i j : Fin 5) :
    sq ((F z).1.1 i) ((F z).1.2 j) = sq (A z.2.1 (z.1.1 i)) (z.1.2 j) := by
  rcases z with ⟨⟨x,y⟩,a,v,h⟩
  have e := congrFun (congrArg Prod.fst hz) i
  have f := congrFun (congrArg Prod.snd hz) j
  have eq (u w : Vec) : sq u w = N u + N w - 2 * (u ⬝ᵥ w) := by
    rw [sq, measure_sq,N,N,dotProduct,dotProduct,dotProduct,← sum_add_distrib,
      mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [F, Pi.zero_apply,Prod.fst_zero,Prod.snd_zero] at e f ⊢
  rw [eq,eq,adj,dotProduct_add]
  linarith

def X : Part := ![![1,0,0],![-1,0,0],![0,1,0],![0,-1,0],![0,0,1]]
def Y : Part := ![![0,0,1],![0,0,-1],![3/5,4/5,0],![3/5,0,4/5],![0,3/5,4/5]]
def base : Input := ((X,Y),0,0,3)

@[simp] lemma A0 (x : Vec) : A 0 x = (2:ℝ) • x := by
  simp [A,show act 0 x = 0 by ext; simp [act]]

lemma base_zero : (F base).2 = 0 := by
  ext i <;> fin_cases i <;> norm_num [F,base,N,X,Y,dotProduct,Fin.sum_univ_succ]

end Rigidity.E3.Twist
