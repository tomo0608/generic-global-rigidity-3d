module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorLine

@[expose] public section

/-! Collapse a new centre along a marked line. If it is impossible
to correct a terminal at the limit, the corresponding four columns
remain independent in a neighbourhood. -/
noncomputable section
open Finset Matrix Module Filter Topology
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {N : Finset (Fin n)} {p : Config n 2} {u r : Config n 3}
  {v i j k : Fin n} {y : Point 2} {M : Submodule ℝ (Config n 3)}

lemma good_label (hp : AlgebraicGeneric p) (big : 4 ≤ N.card) (i : Fin n) : Good p N (p i) := by
  have size : 3 ≤ (N.erase i).card := by
    by_cases hi : i ∈ N
    · rw [card_erase_of_mem hi]; omega
    rw [erase_eq_of_notMem hi]; omega
  obtain ⟨Y,ys,yn⟩ := exists_subset_card_eq size
  let e := (equivFinOfCardEq yn).symm
  let f : Fin 3 → Fin n := fun a => (e a).val
  have unit := frame_unit hp i f (fun _ _ h => e.injective (Subtype.ext h))
    (fun a => (mem_erase.mp (ys (e a).property)).1)
  intro x h
  apply mulVec_injective_of_isUnit unit
  rw [mulVec_zero]
  exact funext fun a => h _ (mem_erase.mp (ys (e a).property)).2

lemma row_cont (a : Point 2) (k : Fin 3) : Continuous (fun y => cofactorRow (y - a) k) := by
  fin_cases k <;> simp [cofactorRow] <;> fun_prop

lemma open_inj {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Point 2 → Matrix I J ℝ) (c : Continuous A) (inj : Function.Injective (A y).mulVec) :
    ∀ᶠ x in 𝓝 y, Function.Injective (A x).mulVec := by
  have h := isOpen_ne_fun (c.matrix_transpose.matrix_mul c).matrix_det (continuous_const (y := 0))
  exact Filter.eventually_of_mem (h.mem_nhds ((Four.gram_inj _).mpr inj))
    fun _ k => (Four.gram_inj _).mp k

lemma Good.near (h : Good p N y) : ∀ᶠ x in 𝓝 y, Good p N x := by
  let A (t : Point 2) : Matrix N (Fin 3) ℝ := .of fun a k => cofactorRow (t - p a) k
  have c : Continuous A := continuous_matrix fun a k => row_cont _ _
  have inj : Function.Injective (A y).mulVec := by
    intro a b e
    apply sub_eq_zero.mp
    apply h
    intro i hi
    rw [dotProduct_sub,sub_eq_zero]
    exact congrFun e ⟨i,hi⟩
  filter_upwards [open_inj A c inj] with x hx
  intro a e
  apply hx
  rw [mulVec_zero]
  exact funext fun i => e i i.property

lemma Good.no_near (h : Good p N y) (bad : ¬ Can p N y u) :
    ∀ᶠ x in 𝓝 y, ¬ Can p N x u := by
  let A (t : Point 2) : Matrix N (Fin 4) ℝ := .of fun a =>
    Fin.cons (-(cofactorRow (t - p a) ⬝ᵥ u a)) (cofactorRow (t - p a))
  have c : Continuous A := by
    apply continuous_matrix
    intro a k
    cases k using Fin.cases with
    | zero =>
      simp only [A,of_apply,Fin.cons_zero,dotProduct]
      exact (continuous_finsetSum _ fun i _ => (row_cont _ _).mul continuous_const).neg
    | succ k =>
      simp only [A,of_apply,Fin.cons_succ]
      exact row_cont _ _
  have eval (t : Point 2) (z : Point 4) (a : N) : (A t *ᵥ z) a =
      cofactorRow (t - p a) ⬝ᵥ ((fun k => z k.succ) - z 0 • u a) := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    simp only [A,mulVec,of_apply,dotProduct,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero]
    ring
  have inj : Function.Injective (A y).mulVec := by
    change Function.Injective (A y).mulVecLin
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    change A y *ᵥ z = 0 at hz
    have zero (a : N) : cofactorRow (y - p a) ⬝ᵥ ((fun k => z k.succ) - z 0 • u a) = 0 :=
      (eval y z a).symm.trans (congrFun hz _)
    have first : z 0 = 0 := by
      by_contra nz
      apply bad
      refine ⟨(z 0)⁻¹ • (fun k : Fin 3 => z k.succ),fun a ha => ?_⟩
      have t := zero ⟨a,ha⟩
      simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at t ⊢
      rw [sub_eq_zero.mp t,inv_mul_cancel_left₀ nz,sub_self]
    have rest : (fun k : Fin 3 => z k.succ) = 0 :=
      h _ fun a ha => by simpa [first] using zero ⟨a,ha⟩
    funext k
    cases k using Fin.cases with
    | zero => exact first
    | succ k => exact congrFun rest k
  filter_upwards [open_inj A c inj] with x hx
  rintro ⟨z,e⟩
  have eq : (Fin.cons 1 z : Point 4) = 0 := by
    apply hx
    rw [mulVec_zero]
    funext a
    rw [eval]
    simpa using e _ a.property
  exact one_ne_zero (congrFun eq 0 : (1 : ℝ) = 0)

lemma near_line {P : Point 2 → Prop} (h : ∀ᶠ y in 𝓝 (p i), P y) (j : Fin n) :
    ∃ y, OnLine p i j y ∧ P y := by
  let f (t : ℝ) := p i + t • (p i - p j)
  have c : Continuous f := by unfold f; fun_prop
  have l : Tendsto f (𝓝[>] 0) (𝓝 (p i)) := by
    simpa [f] using (c.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  obtain ⟨t,a,b⟩ := ((l.eventually h).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  refine ⟨f t,⟨t,t+1,b.ne',by positivity,?_,?_⟩,a⟩
  · exact add_sub_cancel_left _ _
  unfold f
  rw [add_smul,one_smul]
  abel

lemma Weak.fix (w : Weak p N v M 3) (hp : AlgebraicGeneric p) (big : 4 ≤ N.card)
    (h : u ∈ M) (hi : i ∈ N) (hj : j ∈ N) : rate p u i j = 0 := by
  obtain ⟨y,l,g⟩ := near_line (good_label hp big i).near j
  exact (w.rigid g h).zero hi hj l

lemma Weak.correct_zero (w : Weak p N v M 4) (hp : AlgebraicGeneric p) (big : 4 ≤ N.card)
    (h : u ∈ M) (m : r ∈ M) (hi : i ∈ N) (hj : j ∈ N)
    (z : rate p u i j = 0) (nz : rate p r i j ≠ 0) : Correct p N u i := by
  by_contra bad
  have g := good_label hp big i
  obtain ⟨y,l,g',fail⟩ := near_line (g.near.and (g.no_near (u := u) bad)) j
  exact fail (w.line g' h m hi hj l z nz)

lemma correct_sum {x : ℝ} (a : Correct p N (u - x • r) i) (b : Correct p N r i) :
    Correct p N u i := by
  obtain ⟨s,k⟩ := a
  obtain ⟨t,l⟩ := b
  refine ⟨s + x • t,fun j hj => ?_⟩
  have eq : s + x • t - u j = s - (u - x • r) j + x • (t - r j) := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_sub]
    abel
  rw [eq,dotProduct_add,dotProduct_smul,k _ hj,l _ hj,smul_zero,add_zero]

lemma Weak.correct (w : Weak p N v M 4) (hp : AlgebraicGeneric p) (big : 4 ≤ N.card)
    (h : u ∈ M) (hi : i ∈ N) (hj : j ∈ N) (hk : k ∈ N)
    (a : ∃ r ∈ M, rate p r i j = 0 ∧ rate p r i k ≠ 0)
    (b : ∃ r ∈ M, rate p r i j ≠ 0 ∧ rate p r i k = 0) : Correct p N u i := by
  obtain ⟨r,m,z,nz⟩ := a
  obtain ⟨q,g,nz',_⟩ := b
  have c := w.correct_zero hp big m g hi hj z nz'
  let x := rate p u i k / rate p r i k
  apply correct_sum (x := x) _ c
  apply w.correct_zero hp big (M.sub_mem h (M.smul_mem x m)) m hi hk _ nz
  rw [rate_sub,div_mul_cancel₀ _ nz,sub_self]

end Rigidity.E3.Cofactor
