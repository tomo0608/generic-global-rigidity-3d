import Rigidity.StarFinite
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Algebra.Polynomial.FieldDivision
open Polynomial Module Filter
noncomputable section
namespace Rigidity.Star

/-- Except at finitely many centers, the first n Taylor coefficients
separate a polynomial subspace of dimension at most n. -/
theorem jets (n : ℕ) (U : Submodule ℝ ℝ[X]) [FiniteDimensional ℝ U]
    (hd : finrank ℝ U ≤ n) :
    ∀ᶠ a : ℝ in cofinite, ∀ p ∈ U, (X - C a)^n ∣ p → p = 0 := by
  induction n generalizing U with
  | zero =>
    have hs := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    exact Eventually.of_forall fun _ p hp _ => congrArg Subtype.val
      (hs.elim (⟨p,hp⟩ : U) 0)
  | succ n ih =>
    by_cases hs : Subsingleton U
    · exact Eventually.of_forall fun _ p hp _ => congrArg Subtype.val
        (hs.elim (⟨p,hp⟩ : U) 0)
    haveI : Nontrivial U := not_subsingleton_iff_nontrivial.mp hs
    obtain ⟨f,hf⟩ := exists_ne (0 : U)
    have nf : f.val ≠ 0 := fun e => hf (Subtype.ext e)
    let D := (wronskianBilin ℝ f.val).comp U.subtype
    have hk : f ∈ LinearMap.ker D := wronskian_self_eq_zero _
    haveI : Nontrivial (LinearMap.ker D) :=
      ⟨⟨⟨f,hk⟩,0,fun e => hf (congrArg Subtype.val e)⟩⟩
    have dk := (finrank_pos_iff (R := ℝ)).mpr (inferInstance : Nontrivial (LinearMap.ker D))
    have dr : finrank ℝ (LinearMap.range D) ≤ n := by
      have := D.finrank_range_add_finrank_ker
      omega
    have avoid : ∀ᶠ a in cofinite, ¬ f.val.IsRoot a := by
      rw [eventually_cofinite]
      simpa using finite_setOf_isRoot nf
    filter_upwards [avoid,ih (LinearMap.range D) dr] with a ha good
    intro p hp div
    have dw : (X - C a)^n ∣ wronskian f.val p := by
      have dp := pow_sub_one_dvd_derivative_of_pow_dvd div
      rw [Nat.succ_sub_one] at dp
      exact dvd_sub (dvd_mul_of_dvd_right dp _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.le_succ n)).trans div) _)
    have w := good _ ⟨⟨p,hp⟩,rfl⟩ dw
    by_contra np
    have root := dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans div)
    apply ha
    apply isRoot_of_isRoot_of_dvd_derivative_mul np _ root
    change f.val * derivative p - derivative f.val * p = 0 at w
    rw [mul_comm,sub_eq_zero.mp w]
    exact dvd_mul_left _ _

def family {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (s : Fin n → Bool) : ℝ[X] :=
  ∏ i, if s i then (X - C (a i))^m else 1

lemma family_cons {n : ℕ} (m : ℕ) (a : Fin n → ℝ) (x : ℝ)
    (b : Bool) (s : Fin n → Bool) :
    family m (Fin.cons x a) (Fin.cons b s) =
      (if b then (X - C x)^m else 1) * family m a s := by
  unfold family
  rw [Fin.prod_univ_succ]
  simp

theorem extend_family {n m : ℕ} {a : Fin n → ℝ} (h : LinearIndependent ℝ (family m a))
    (hm : 2^n ≤ m) : ∀ᶠ x in cofinite, LinearIndependent ℝ (family m (Fin.cons x a)) := by
  classical
  let U := Submodule.span ℝ (Set.range (family m a))
  have hd : finrank ℝ U ≤ m := by
    apply (finrank_range_le_card (R := ℝ) (family m a)).trans
    simpa [Fintype.card_fun] using hm
  haveI : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  filter_upwards [jets m U hd] with x good
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  let e := Fin.consEquiv (n := n) (fun _ => Bool)
  let L := fun b : Bool => ∑ s : Fin n → Bool, c (Fin.cons b s) • family m a s
  have sum : (X - C x)^m * L true + L false = 0 := by
    rw [← e.sum_comp (fun s => c s • family m (Fin.cons x a) s),
      Fintype.sum_prod_type,Fintype.sum_bool] at hc
    simpa [e,Fin.consEquiv,L,family_cons,Finset.mul_sum,mul_smul_comm] using hc
  have hf : L false = 0 := by
    apply good
    · exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self s)))
    · exact ⟨-L true,by rw [mul_neg,← neg_eq_iff_add_eq_zero.mpr sum]⟩
  rw [hf,add_zero] at sum
  have ht : L true = 0 := (mul_eq_zero.mp sum).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero _))
  intro s
  rw [← Fin.cons_self_tail s]
  cases s 0
  · exact h (fun t => c (Fin.cons false t)) hf _
  · exact h (fun t => c (Fin.cons true t)) ht _

theorem independent_family (n m : ℕ) (hm : 2^(n-1) ≤ m) :
    ∃ a : Fin n → ℝ, LinearIndependent ℝ (family m a) := by
  induction n with
  | zero =>
    refine ⟨0,Fintype.linearIndependent_iff.mpr ?_⟩
    intro c hc i
    rw [Fintype.sum_unique] at hc
    simp [family] at hc
    exact (congrArg c (Subsingleton.elim i _)).trans hc
  | succ n ih =>
    rw [Nat.succ_sub_one] at hm
    obtain ⟨a,ha⟩ := ih ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 1)).trans hm)
    obtain ⟨x,hx⟩ := (extend_family ha hm).exists
    exact ⟨Fin.cons x a,hx⟩
end Rigidity.Star
