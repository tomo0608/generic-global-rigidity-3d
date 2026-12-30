import Rigidity.FiberConstant
import Mathlib.Analysis.Calculus.Implicit
open Filter Topology Set Function Matrix
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ} {x : Config n d}

def RelationExp (p : ℝ) (R : Config n d → Config n d → Prop) :=
  ∀ (ι : Type) (a b : Fin n → Fin d → ι), ∃ φ : Formula ι, ∀ u : ι → ℝ,
    φ.holds p u ↔ R (fun i k => u (a i k)) (fun i k => u (b i k))

lemma RelationExp.project {R : Config n d → Config n d → Prop} (h : RelationExp p R)
    (S : Finset (Fin n × Fin d)) :
    RelationExp p (fun x y => ∃ z, R x z ∧ ∀ i k, (i,k) ∉ S → z i k = y i k) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι a b
    obtain ⟨φ,hφ⟩ := h ι a b
    refine ⟨φ,fun u => ?_⟩
    rw [hφ]
    constructor
    · exact fun hx => ⟨_,hx,fun _ _ _ => rfl⟩
    · rintro ⟨z,hz,e⟩
      have eq : z = fun i k => u (b i k) := funext fun i => funext fun k => e i k (by simp)
      rwa [← eq]
  | @insert j S hj ih =>
    intro ι a b
    let c := fun i k => if (i,k) = j then none else some (b i k)
    obtain ⟨φ,hφ⟩ := ih (Option ι) (fun i k => some (a i k)) c
    refine ⟨.ex φ,fun u => ?_⟩
    simp only [Formula.holds,hφ,Option.elim_some]
    constructor
    · rintro ⟨t,z,hz,e⟩
      refine ⟨z,hz,?_⟩
      intro i k out
      simp only [Finset.mem_insert,not_or] at out
      simpa [c,out.1] using e i k out.2
    · rintro ⟨z,hz,e⟩
      refine ⟨z j.1 j.2,z,hz,?_⟩
      intro i k out
      by_cases eq : (i,k) = j
      · subst j; simp [c]
      · simpa [c,eq] using e i k (by simp [eq,out])

lemma RelationExp.interior {R : Config n d → Config n d → Prop} (h : RelationExp p R)
    (hx : PGeneric p x) (he : ∃ y, R x y) :
    (interior {z | ∃ y, R z y}).Nonempty := by
  obtain ⟨φ,hφ⟩ := h.project Finset.univ (Fin n × Fin d) Prod.mk Prod.mk
  have iff (z : Config n d) : φ.holds p (flat z) ↔ ∃ y, R z y := by
    simpa [flat] using hφ (flat z)
  obtain ⟨u,hu⟩ := hx φ ((iff x).mpr he)
  have cf : Continuous (flat (n:=n) (d:=d)) := by unfold flat; fun_prop
  let z : Config n d := fun i k => u (i,k)
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  have ht : Tendsto flat (𝓝 z) (𝓝 u) := cf.continuousAt.tendsto
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hu)] with w hw
  exact (iff w).mp hw

lemma measurement_def (hp : 1 < p) (e : Edge G) :
    DefFn p (fun x : Config n d => measurements G p x e) := by
  have coord (i : Fin n) (k : Fin d) : DefFn p (fun x : Config n d => x i k) :=
    fun _ a t => ⟨.eq (.var (a i k)) t,fun _ => Iff.rfl⟩
  apply DefFn.sum Finset.univ (f := fun k x => |diff x (e,k)| ^ p)
  intro k
  have eq : (fun x : Config n d => |diff x (e,k)|^p) =
      fun x => weights G p x (e,k) * diff x (e,k) := by
    funext y
    unfold weights
    let t := diff y (e,k)
    by_cases ht : t = 0
    · change |t|^p = (if t < 0 then (-1:ℝ) else 1) * |t|^(p-1) * t
      simp [ht, Real.zero_rpow (show p ≠ 0 by linarith)]
    have z : |t|^p = |t|^(p-1) * |t| := by
      conv_lhs => rw [← sub_add_cancel p 1]
      rw [Real.rpow_add (abs_pos.mpr (by assumption)),Real.rpow_one]
    change |t|^p = (if t < 0 then (-1:ℝ) else 1) * |t|^(p-1) * t
    rw [z]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  rw [eq]
  exact (weight_formula hp _).mul ((coord _ _).sub (coord _ _))

lemma same_def (hp : 1 < p) :
    RelationExp p (fun x y : Config n d => measurements G p x = measurements G p y) := by
  have aux (S : Finset (Edge G)) :
      RelationExp p (fun x y : Config n d => ∀ e ∈ S, measurements G p x e = measurements G p y e) := by
    induction S using Finset.induction_on with
    | empty => exact fun _ _ _ => ⟨.eq .exponent .exponent,by simp [Formula.holds]⟩
    | @insert e S he ih =>
      intro ι a b
      obtain ⟨φ,hφ⟩ := ih ι a b
      obtain ⟨A,hA⟩ := measurement_def (d := d) hp e (Option ι) (fun i k => some (a i k)) (.var none)
      obtain ⟨B,hB⟩ := measurement_def (d := d) hp e (Option ι) (fun i k => some (b i k)) (.var none)
      refine ⟨.conj (.ex (.conj A B)) φ,fun u => ?_⟩
      simp only [Formula.holds,hφ,hA,hB,Term.eval,Option.elim_none,Option.elim_some,
        Finset.forall_mem_insert]
      simp [eq_comm]
  simpa [funext_iff] using aux Finset.univ

open Four in
lemma critical_relation (hp : 1 < p) :
    RelationExp p (fun x y : Config n d => IndependentAt G p x ∧
      measurements G p x = measurements G p y ∧ ¬ IndependentAt G p y) := by
  let M := fun z : Config n d => rowMatrix (weights G p z)
  have iff (z) : (M z * (M z)ᵀ).det ≠ 0 ↔ IndependentAt G p z :=
    (gram_surj (M z)).trans (row_surj _)
  have gram := DefFn.gram (A := M) (p := p) (fun e i => def_row hp e i)
  intro ι a b
  obtain ⟨A,hA⟩ := gram ι a (.rat 0)
  obtain ⟨B,hB⟩ := gram ι b (.rat 0)
  obtain ⟨C,hC⟩ := same_def (G := G) hp ι a b
  refine ⟨.conj (.neg A) (.conj C (.neg (.neg B))),fun u => ?_⟩
  simp only [Formula.holds,hA,hB,hC,Term.eval,Rat.cast_zero,← iff,Ne]

def criticalValues (G : Graph n) (d : ℕ) (p : ℝ) :=
  measurements G p '' {y : Config n d | ¬ IndependentAt G p y}

theorem regular_of_empty_interior (hp : 1 < p) (hx : PGeneric p x)
    (ind : IndependentAt G p x) (small : interior (criticalValues G d p) = ∅)
    {y : Config n d} (eq : measurements G p x = measurements G p y) :
    IndependentAt G p y := by
  by_contra no
  obtain ⟨z,hz⟩ := (critical_relation (G := G) hp).interior hx ⟨y,ind,eq,no⟩
  have hn := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨w,iz,_⟩ := mem_of_mem_nhds hn
  have sur : Surjective (derivAll G p z) := by
    intro v
    obtain ⟨u,hu⟩ := fullRows_iff_surjective.mp iz (fun e => v e / p)
    refine ⟨u,?_⟩
    funext e
    rw [deriv_apply,hu]
    exact mul_div_cancel₀ _ (by linarith)
  have hm := (all_strict (G := G) (x := z) hp).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr sur)
  have inside : measurements G p z ∈ interior (criticalValues G d p) := by
    rw [mem_interior_iff_mem_nhds,← hm]
    apply Filter.mem_of_superset (Filter.image_mem_map hn)
    rintro _ ⟨a,⟨b,_,he,nb⟩,rfl⟩
    exact ⟨b,nb,he.symm⟩
  rw [small] at inside
  exact inside
end Rigidity
