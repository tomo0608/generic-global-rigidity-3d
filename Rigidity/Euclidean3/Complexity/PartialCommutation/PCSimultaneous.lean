import Rigidity.Euclidean3.Complexity.PartialCommutation.PCSystem
import Rigidity.Euclidean3.Complexity.LinearAlgebra.GridRank

/-! One substitution attaining finitely many rank bounds. Each bound
persists away from the finitely many roots of a nonzero minor along
a rational line through one of its witnesses. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Classical
namespace Rigidity.E3.PC
variable {α β ι κ : Type} {d : Fin 3 → ℕ}

def mix (M N : Point α d) (s : ℚ) : Point α d := (1 - s) • M + s • N

@[simp] lemma mix_zero (M N : Point α d) : mix M N 0 = M := by simp [mix]

@[simp] lemma mix_one (M N : Point α d) : mix M N 1 = N := by simp [mix]

lemma mix_swap (M N : Point α d) (s : ℚ) : mix N M (1 - s) = mix M N s := by
  rw [mix,mix,sub_sub_cancel,add_comm]

lemma eval_mix [Fintype α] (S : System ι κ α) (M N : Point α d) (s : ℚ) :
    S.eval (mix M N s) = (1 - s) • S.eval M + s • S.eval N := by
  ext a b
  have term (k : Fin 3) (i : α) :
      S.coeff k i a.1 b.1 * Block.embed (d := d) k (mix M N s k i) a.2 b.2 =
        (1 - s) * (S.coeff k i a.1 b.1 * Block.embed (d := d) k (M k i) a.2 b.2) +
          s * (S.coeff k i a.1 b.1 * Block.embed (d := d) k (N k i) a.2 b.2) := by
    simp only [Block.embed,Matrix.of_apply,mix,Pi.add_apply,Pi.smul_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    split <;> ring
  simp only [System.eval,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    term,sum_add_distrib,← mul_sum]
  ring

section Rank
variable [Fintype ι] [Fintype κ]

theorem polynomial_rank_eventually (A : Matrix ι κ ℚ[X]) (b : ℚ) :
    ∀ᶠ s : ℚ in cofinite, (A.map (evalRingHom b)).rank ≤ (A.map (evalRingHom s)).rank := by
  obtain ⟨r,c,h⟩ := rank_minor (A.map (evalRingHom b))
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det] at h
  have nz : (A.submatrix r c).det ≠ 0 := fun z => h (by rw [z,map_zero])
  have g : ∀ᶠ s : ℚ in cofinite, evalRingHom s (A.submatrix r c).det ≠ 0 := by
    rw [eventually_cofinite]
    simpa only [ne_eq,not_not] using finite_setOf_isRoot nz
  filter_upwards [g] with s hs
  apply minor_le_rank _ (r := r) (c := c)
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact hs

variable [Fintype α]

theorem mix_rank_at (S : System ι κ α) (M N : Point α d) (b : ℚ) :
    ∀ᶠ s : ℚ in cofinite, (S.eval (mix M N b)).rank ≤ (S.eval (mix M N s)).rank := by
  let A := Matrix.of fun i j => (1-X) * C (S.eval M i j) + X * C (S.eval N i j)
  have eq (s : ℚ) : A.map (evalRingHom s) = S.eval (mix M N s) := by
    rw [eval_mix]
    ext i j
    simp [A]
    exact mul_comm _ _
  simpa only [eq] using polynomial_rank_eventually A b

theorem mix_rank (S : System ι κ α) (M N : Point α d) :
    ∀ᶠ s : ℚ in cofinite, (S.eval M).rank ≤ (S.eval (mix M N s)).rank ∧
      (S.eval N).rank ≤ (S.eval (mix M N s)).rank := by
  simpa only [mix_zero,mix_one] using (mix_rank_at S M N 0).and (mix_rank_at S M N 1)

end Rank

/-- Every rational line starting in the set stays there except at
finitely many parameters. -/
def MixOpen (P : Point α d → Prop) : Prop :=
  ∀ M N, P M → ∀ᶠ s : ℚ in cofinite, P (mix M N s)

lemma MixOpen.right {P : Point α d → Prop} (h : MixOpen P) (M N : Point α d) (hn : P N) :
    ∀ᶠ s : ℚ in cofinite, P (mix M N s) := by
  have inj : Function.Injective (fun s : ℚ => 1 - s) := sub_right_injective
  simpa only [mix_swap] using inj.tendsto_cofinite.eventually (h N M hn)

lemma MixOpen.and {P Q : Point α d → Prop} (h : MixOpen P) (k : MixOpen Q) :
    MixOpen (fun M => P M ∧ Q M) :=
  fun M N e => (h M N e.1).and (k M N e.2)

lemma MixOpen.forall_finset (I : Finset β) (P : β → Point α d → Prop)
    (op : ∀ i ∈ I, MixOpen (P i)) : MixOpen (fun M => ∀ i ∈ I, P i M) := by
  intro M N h
  exact (eventually_all_finset I).mpr fun i hi => op i hi M N (h i hi)

lemma MixOpen.forall_finite [Finite β] (P : β → Point α d → Prop)
    (op : ∀ i, MixOpen (P i)) : MixOpen (fun M => ∀ i, P i M) := by
  intro M N h
  exact eventually_all.mpr fun i => op i M N (h i)

theorem rank_mixOpen [Fintype α] [Fintype ι] [Fintype κ] (S : System ι κ α) (r : ℕ) :
    MixOpen (fun M : Point α d => r ≤ (S.eval M).rank) := by
  intro M N h
  filter_upwards [mix_rank S M N] with s hs
  exact h.trans hs.1

theorem simultaneous_finset (I : Finset β) (P : β → Point α d → Prop)
    (op : ∀ i ∈ I, MixOpen (P i)) (sat : ∀ i ∈ I, ∃ M, P i M) :
    ∃ M, ∀ i ∈ I, P i M := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i I _ ih =>
    have op' (j) (hj : j ∈ I) := op j (mem_insert_of_mem hj)
    obtain ⟨M,h⟩ := ih op' (fun j hj => sat j (mem_insert_of_mem hj))
    obtain ⟨N,k⟩ := sat i (mem_insert_self _ _)
    have a := MixOpen.forall_finset I P op' M N h
    have b := (op i (mem_insert_self _ _)).right M N k
    obtain ⟨s,x,y⟩ := (a.and b).exists
    refine ⟨mix M N s,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|m
    · exact y
    exact x j m

theorem simultaneous [Finite β] (P : β → Point α d → Prop) (op : ∀ i, MixOpen (P i))
    (sat : ∀ i, ∃ M, P i M) : ∃ M, ∀ i, P i M := by
  letI := Fintype.ofFinite β
  obtain ⟨M,h⟩ := simultaneous_finset univ P (fun i _ => op i) (fun i _ => sat i)
  exact ⟨M,fun i => h _ (mem_univ i)⟩

theorem simultaneous_rank [Finite β] [Fintype α] {I J : β → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] (S : ∀ i, System (I i) (J i) α)
    (r : β → ℕ) (sat : ∀ i, ∃ M : Point α d, r i ≤ ((S i).eval M).rank) :
    ∃ N : Point α d, ∀ i, r i ≤ ((S i).eval N).rank :=
  simultaneous (fun i M => r i ≤ ((S i).eval M).rank) (fun i => rank_mixOpen (S i) (r i)) sat

end Rigidity.E3.PC
