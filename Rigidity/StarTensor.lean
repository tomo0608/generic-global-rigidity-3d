import Rigidity.StarJets
open Module Polynomial Finset
noncomputable section
namespace Rigidity.Star

variable {S : Type} [Fintype S]

lemma eval_independent {p : S → ℝ[X]} (h : LinearIndependent ℝ p) :
    LinearIndependent ℝ (fun i x => eval x (p i)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  apply h c
  apply Polynomial.funext
  intro x
  simpa [eval_finset_sum,eval_smul,Finset.sum_apply] using congrFun hc x

def tensor (f : S → ℝ → ℝ) {d : ℕ} (s : Fin d → S) (z : Point d) :=
  ∏ k, f (s k) (z k)

lemma tensor_independent {f : S → ℝ → ℝ} (hf : LinearIndependent ℝ f) (d : ℕ) :
    LinearIndependent ℝ (tensor f (d := d)) := by
  classical
  induction d with
  | zero =>
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fintype.sum_unique] at hc
    have e := congrFun hc 0
    simp [tensor] at e
    exact (congrArg c (Subsingleton.elim i _)).trans e
  | succ d ih =>
    rw [Fintype.linearIndependent_iff] at hf ih ⊢
    intro c hc
    let e := Fin.consEquiv (n := d) (fun _ => S)
    rw [← e.sum_comp (fun s => c s • tensor f s),Fintype.sum_prod_type] at hc
    have h (z : Point d) (i : S) :
        ∑ s : Fin d → S, c (Fin.cons i s) * tensor f s z = 0 := by
      apply hf (fun j => ∑ s : Fin d → S, c (Fin.cons j s) * tensor f s z) _ i
      funext x
      have t (j : S) (s : Fin d → S) :
          tensor f (e (j,s)) (Fin.cons x z) = f j x * tensor f s z := by
        unfold tensor
        rw [Fin.prod_univ_succ]
        simp [e]
      have hh := congrFun hc (Fin.cons x z)
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,t] at hh
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sum_mul]
      rw [← hh]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro s _
      change c (Fin.cons j s) * _ * _ = c (Fin.cons j s) * _
      ring
    intro s
    rw [← Fin.cons_self_tail s]
    apply ih (fun t => c (Fin.cons (s 0) t)) _ (Fin.tail s)
    funext z
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h z (s 0)

lemma sample_basis {Z : Type} {f : S → Z → ℝ} (hf : LinearIndependent ℝ f) :
    ∃ z : S → Z, LinearIndependent ℝ (fun i j => f j (z i)) := by
  classical
  let v := fun z j => f j z
  have top : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra ne
    obtain ⟨L,nL,hL⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
    let b := Pi.basisFun ℝ S
    have hz : ∑ i, L (b i) • f i = 0 := by
      funext z
      have h : L (v z) = 0 := hL (Submodule.subset_span (Set.mem_range_self z))
      have t := congrArg L (b.sum_repr (v z))
      rw [h,map_sum] at t
      simpa [b,Pi.basisFun_repr,sum_apply,v,mul_comm] using t
    apply nL
    apply b.ext
    exact fun i => (Fintype.linearIndependent_iff.mp hf _ hz i)
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℝ v
  haveI := hi.finite
  letI := Fintype.ofFinite κ
  have card := finrank_eq_card_basis (Basis.mk hi (by rw [hs,top]))
  rw [finrank_pi] at card
  let e := Fintype.equivOfCardEq card
  exact ⟨a ∘ e,hi.comp e e.injective⟩
end Rigidity.Star
