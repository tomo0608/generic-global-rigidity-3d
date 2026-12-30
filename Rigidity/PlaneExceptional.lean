import Rigidity.PlaneCurrent
import Rigidity.ExpSum
open Matrix Set
open scoped Classical
noncomputable section
namespace Rigidity.Plane
variable {n : ℕ} {G : Graph n} {x : Config n 2}

lemma exp_det {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    (h : ∀ i j, ExpSum (fun t => A t i j)) : ExpSum (fun t => (A t).det) := by
  simp only [Matrix.det_apply']
  apply ExpSum.sum
  intro π _
  apply ExpSum.mul (ExpSum.const _)
  apply ExpSum.prod
  intro i _
  exact h _ _

lemma exp_weight (i : Slot G 2) (h : diff x i ≠ 0) :
    ExpSum (fun p => weights G p x i) := by
  unfold weights
  apply ExpSum.mul (ExpSum.const _)
  have eq : (fun p : ℝ => |diff x i| ^ (p-1)) = fun p =>
      Real.exp (-Real.log |diff x i|) * Real.exp (Real.log |diff x i| * p) := by
    funext p
    rw [Real.rpow_def_of_pos (abs_pos.mpr h),← Real.exp_add]
    congr 1
    ring
  rw [eq]
  exact ExpSum.atom _ _

theorem exp_cleared (e : Edge G) (W : Edge G → Config n 2)
    (a v : Fin (n - cc G - 1) → Fin n → ℝ) (nz : ∀ i : Slot G 2, diff x i ≠ 0) :
    ExpSum (fun p => (clearedMatrix e W a v x (weights G p x)).det) := by
  apply exp_det
  intro i j
  simp only [clearedMatrix,of_apply,cofactor,LinearMap.coe_mk,AddHom.coe_mk]
  apply exp_det
  intro l m
  simp only [updateCol_apply]
  by_cases hm : m = e
  · simp only [if_pos hm]
    exact (((ExpSum.const _).mul (exp_weight _ (nz _))).mul (ExpSum.const _)).mul (ExpSum.const _)
  simp only [if_neg hm,test,of_apply,rate]
  apply ExpSum.sum
  intro k _
  exact (exp_weight _ (nz _)).mul (ExpSum.const _)

theorem finite_bad_region (hc : ForestCircuit G 2) (s : Slot G 2 → Bool) :
    {p : ℝ | 1 < p ∧ (region s).Nonempty ∧ ¬ ∃ z ∈ region s, AxisWitness G p 0 z}.Finite := by
  by_cases ne : (region s).Nonempty
  · obtain ⟨b,hb,nz,e,W,a,v,d⟩ :=
      (dense_irrational irrational_sqrt_two (circuit_formal hc)).inter_open_nonempty
        _ (region_open s) ne
    have strict (i : Slot G 2) : diff b i ≠ 0 := (mul_ne_zero_iff.mp (hb i).ne').2
    have nn : (clearedMatrix e W a v b (weights G (Real.sqrt 2) b)).det ≠ 0 := by
      rw [cleared_eq e W a v nz,det_smul]
      exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => nz f)) d
    apply ((exp_cleared e W a v strict).finite_zeros nn).subset
    rintro p ⟨hp,_,no⟩
    refine ⟨hp.le,?_⟩
    by_contra h
    rw [cleared_eq e W a v nz,det_smul] at h
    exact no ⟨b,hb,nz,e,W,a,v,right_ne_zero_of_mul h⟩
  simp [ne]

theorem finite_bad_circuit (hc : ForestCircuit G 2) :
    {p : ℝ | 1 < p ∧ ¬ ChamberWitness G p}.Finite := by
  apply (Set.finite_iUnion (finite_bad_region hc)).subset
  rintro p ⟨hp,h⟩
  unfold ChamberWitness at h
  push_neg at h
  obtain ⟨s,ne,no⟩ := h
  exact mem_iUnion.mpr ⟨s,hp,ne,fun ⟨z,hz,w⟩ => no z hz w⟩

def exceptional (n : ℕ) := {p : ℝ | 1 < p ∧ p ≠ 2 ∧
  ∃ (G : Graph n) (x : Config n 2), PGeneric p x ∧ TwoConnected G ∧
    Redundant G 2 ∧ ¬ Global G p x}

theorem exceptional_finite (n : ℕ) : (exceptional n).Finite := by
  let I := {C : Graph n // ForestCircuit C 2}
  have f := Set.finite_iUnion (fun i : I => finite_bad_circuit i.property)
  apply f.subset
  rintro p ⟨hp,hne,G,x,hx,two,red,bad⟩
  by_contra no
  apply bad
  apply global_of_chambers hp hne hx two red
  intro C _ hc
  exact of_not_not fun fail => no (mem_iUnion.mpr ⟨⟨C,hc⟩,hp,fail⟩)

theorem exceptional_rational {p : ℝ} (h : p ∈ exceptional n) : ∃ q : ℚ, (q : ℝ) = p := by
  obtain ⟨hp,_,G,x,hx,two,red,bad⟩ := h
  exact of_not_not fun ir => bad (global_irrational hp ir hx two red)

theorem global_cofinite (n : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ p ∈ E, ∃ q : ℚ, (q : ℝ) = p) ∧
      ∀ p : ℝ, 1 < p → p ≠ 2 → p ∉ E → ∀ (G : Graph n) (x : Config n 2),
        PGeneric p x → TwoConnected G → Redundant G 2 → Global G p x := by
  refine ⟨exceptional n,exceptional_finite n,fun _ h => exceptional_rational h,?_⟩
  intro p hp hne out G x hx two red
  exact of_not_not fun fail => out ⟨hp,hne,G,x,hx,two,red,fail⟩
end Rigidity.Plane

namespace Rigidity.Plane
open SimpleGraph
open scoped Classical
attribute [local instance] compType
variable {n : ℕ} {G : Graph n} {x : Config n 2}

theorem global_large_den (q : ℚ) (hp : 1 < (q : ℝ)) (hne : (q : ℝ) ≠ 2)
    (den : n - 2 < q.den) (hx : PGeneric (q : ℝ) x)
    (two : TwoConnected G) (red : Redundant G 2) : Global G (q : ℝ) x := by
  apply global_of_first_axis hp hne hx two red
  intro C _ hc
  have hn := two.1
  let v : Fin n := ⟨0,by omega⟩
  have pos : 0 < cc C := Fintype.card_pos_iff.mpr ⟨C.connectedComponentMk v⟩
  exact dense_separated (separated_of_den q (by omega)) (circuit_formal hc)

theorem exceptional_bounded {p : ℝ} (h : p ∈ exceptional n) :
    ∃ q : ℚ, (q : ℝ) = p ∧ q.den ≤ n - 2 := by
  obtain ⟨q,rfl⟩ := exceptional_rational h
  obtain ⟨hp,hne,G,x,hx,two,red,bad⟩ := h
  exact ⟨q,rfl,le_of_not_gt fun den => bad (global_large_den q hp hne den hx two red)⟩

theorem global_cofinite_bounded (n : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ p ∈ E, ∃ q : ℚ, (q : ℝ) = p ∧ q.den ≤ n - 2) ∧
      ∀ p : ℝ, 1 < p → p ≠ 2 → p ∉ E → ∀ (G : Graph n) (x : Config n 2),
        PGeneric p x → TwoConnected G → Redundant G 2 → Global G p x := by
  refine ⟨exceptional n,exceptional_finite n,fun _ h => exceptional_bounded h,?_⟩
  intro p hp hne out G x hx two red
  exact of_not_not fun fail => out ⟨hp,hne,G,x,hx,two,red,fail⟩
end Rigidity.Plane
