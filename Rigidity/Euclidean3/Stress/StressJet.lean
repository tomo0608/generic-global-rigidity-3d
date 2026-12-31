module

public import Rigidity.Euclidean3.Stress.StressParameters

@[expose] public section

/-! A joint generic stress and placement admit every compatible
infinitesimal variation, even with additional real parameters present. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
open FiveProof
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p v : Config n 3}
  {M B : StressMatrix n} {R : Rule}

lemma rule_sum {ι : Type} [Fintype ι] {x dx : ι → ℝ}
    (h : ∀ i, R.relate (x i) (dx i)) : R.relate (∑ i, x i) (∑ i, dx i) := by
  suffices aux : ∀ s : Finset ι, R.relate (∑ i ∈ s, x i) (∑ i ∈ s, dx i) from aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using R.zero
  | insert i s out ih =>
    rw [sum_insert out,sum_insert out]
    exact R.add (h i) ih

lemma rule_dot {ι : Type} [Fintype ι] {x dx y dy : ι → ℝ}
    (a : ∀ i, R.relate (x i) (dx i)) (b : ∀ i, R.relate (y i) (dy i)) :
    R.relate (x ⬝ᵥ y) (x ⬝ᵥ dy + dx ⬝ᵥ y) := by
  unfold dotProduct
  rw [← sum_add_distrib]
  exact rule_sum fun i => R.mul (a i) (b i)

lemma rule_product (m : ∀ i j, R.relate (M i j) (B i j))
    {x y : Fin n → ℝ} (a : ∀ i, R.relate (x i) (y i)) (zero : M *ᵥ x = 0) :
    M *ᵥ y + B *ᵥ x = 0 :=
  funext fun i => Rule.eqZero (rule_dot (m i) a) (congrFun zero i)

lemma rule_stress (s : Stress G V p M) (m : ∀ i j, R.relate (M i j) (B i j)) :
    Stress G V 0 B := by
  refine ⟨Matrix.ext fun i j => R.unique (s.symm.apply i j ▸ m j i) (m i j),
    fun i j nz => s.support i j (fun e => nz (Rule.eqZero (m i j) e)),?_,?_⟩
  · funext i
    have h : ∑ j, M i j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant i
    simpa [mulVec,dotProduct] using Rule.eqZero (rule_sum (m i)) h
  intro k
  exact B.mulVec_zero

lemma stress_sub (s : Stress G V 0 B) {C : StressMatrix n} (t : Stress G V 0 C)
    (same : ∀ k, B *ᵥ (fun i => p i k) = C *ᵥ (fun i => p i k)) :
    Stress G V p (B - C) := by
  refine ⟨s.symm.sub t.symm,fun i j h => ?_,by rw [sub_mulVec,s.constant,t.constant,sub_zero],
    fun k => by rw [sub_mulVec,same k,sub_self]⟩
  by_cases z : B i j = 0
  · exact t.support i j fun a => h (by simp [z,a])
  exact s.support _ _ z

theorem Parameterized.vary (g : Parameterized G V p M)
    (b : Stress G V 0 B) (compat : ∀ k, M *ᵥ (fun i => v i k) + B *ᵥ (fun i => p i k) = 0)
    {ι : Type} [Finite ι] (z : ι → ℝ) :
    ∃ R : Rule, (∀ i k, R.relate (p i k) (v i k)) ∧
      (∀ i j, R.relate (M i j) (B i j)) ∧ ∀ a, ∃ d, R.relate (z a) d := by
  obtain ⟨_,s,S,ind,inj⟩ := g
  obtain ⟨R,h,u⟩ := Rule.direction ind
    (Sum.elim (flat v) (fun i : S => entries B i.val)) (Sum.elim (entries M) z)
  have vp (i k) : R.relate (p i k) (v i k) := h (.inl (i,k))
  choose w hw using fun i j => u (.inl (i,j))
  let C : StressMatrix n := .of w
  have m (i j) : R.relate (M i j) (C i j) := hw i j
  have c : Stress G V p (C-B) := by
    apply stress_sub (rule_stress s m) b
    intro k
    exact add_left_cancel ((rule_product m (fun i => vp i k) (s.coordinate k)).trans
      (compat k).symm)
  have eq : C = B := sub_eq_zero.mp (inj _ c fun i hi => sub_eq_zero.mpr
    (R.unique (m i.1 i.2) (h (.inr ⟨i,hi⟩))))
  rw [eq] at m
  exact ⟨R,vp,m,fun i => u (.inr i)⟩

end Rigidity.E3.GHT
