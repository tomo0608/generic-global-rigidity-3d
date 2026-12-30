import Rigidity.Euclidean3.Complexity.PartialCommutation.PCImprove
noncomputable section
open Finset Matrix Function
open scoped Classical
namespace Rigidity.E3.PC
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]
  {n : ℕ} {d : Fin 3 → ℕ} {r : ℕ}

/-! A single test of the Schur moments per attempted rank increment. -/
def System.Supported (S : System ι κ α) (J : Finset (Fin 3)) : Prop :=
  ∀ k, k ∉ J → ∀ i, S.coeff k i = 0

abbrev Tester := ∀ {β : Type} [Fintype β] {a b c : ℕ},
  System (Fin a ⊕ Fin b) (Fin a ⊕ Fin c) β → Input β

def Tester.Solves (test : Tester) (J : Finset (Fin 3)) : Prop :=
  ∀ {β : Type} [Fintype β] {a b c : ℕ} (T : System (Fin a ⊕ Fin b) (Fin a ⊕ Fin c) β),
    T.Supported J → (∃ x : Input β, T.detects x.data) → T.detects (test T).data

variable (S : System ι κ α) {J : Finset (Fin 3)} (test : Tester)

theorem System.probe_supported (h : S.Supported J) (M : Point α d) :
    (S.probe M).Supported J := by
  intro k hk p
  have z : (S.inflate M).coeff k p = 0 := by
    ext a b
    simp [inflate,h k hk]
  simp only [probe,normalized,transform,z,Matrix.mul_zero,Matrix.zero_mul]

def System.candidate (x : Input α) (r : ℕ) : Input α :=
  if r * Block.volume x.sizes < (S.eval x.data).rank then x
  else ⟨_,S.liftHit x.data (test (S.probe x.data))⟩

def System.above (r : ℕ) (x : Input α) : Prop := r * Block.volume x.sizes < (S.eval x.data).rank

theorem System.candidate_spec (supp : S.Supported J) (ok : test.Solves J)
    {x : Input α} (g : Good S r x) :
    let y := S.candidate test x r
    r * Block.volume y.sizes < (S.eval y.data).rank ↔ r < S.pcRank := by
  dsimp only
  refine ⟨fun hi => S.lt_pcRank.mpr ⟨_,_,hi⟩,fun hi => ?_⟩
  change S.above r (S.candidate test x r)
  unfold candidate
  by_cases low : r * Block.volume x.sizes < (S.eval x.data).rank
  · rw [if_pos low]; exact low
  · rw [if_neg low]
    have eq := le_antisymm (not_lt.mp low) g.high
    exact S.liftHit_rank x.data eq (ok _ (S.probe_supported supp x.data)
      ((S.probe_iff x.data g.pos eq).mp hi))

abbrev State (α : Type) := ℕ × Input α

def System.tryNext (s : State α) : State α :=
  let y := S.candidate test s.2 s.1
  if s.1 * Block.volume y.sizes < (S.eval y.data).rank then
    (s.1+1,boost S y.data s.1)
  else s

def System.Valid (s : State α) : Prop :=
  Good S s.1 s.2 ∧ Small (Fintype.card ι + Fintype.card κ) s.2

theorem System.valid_le {s : State α} (valid : S.Valid s) : s.1 ≤ S.pcRank :=
  Nat.le_of_mul_le_mul_right
    (valid.1.high.trans ((S.pcRank_le (r := S.pcRank)).mp le_rfl _ _))
    (volume_pos valid.1.pos)

theorem System.tryNext_spec (supp : S.Supported J) (ok : test.Solves J)
    {s : State α} (valid : S.Valid s) :
    S.Valid (S.tryNext test s) ∧ (S.tryNext test s).1 = min (s.1+1) S.pcRank := by
  have iff := S.candidate_spec test supp ok valid.1
  unfold tryNext
  dsimp only
  split
  next hi => exact ⟨boost_spec S hi,(min_eq_left (iff.mp hi)).symm⟩
  next lo =>
    have eq := le_antisymm (S.valid_le valid) (not_lt.mp (mt iff.mpr lo))
    exact ⟨valid,by omega⟩


def System.runSteps (t : ℕ) : State α := (S.tryNext test)^[t] (0,zeroPoint α)

theorem System.runSteps_spec (supp : S.Supported J) (ok : test.Solves J) (t : ℕ) :
    S.Valid (S.runSteps test t) ∧ (S.runSteps test t).1 = min t S.pcRank := by
  induction t with
  | zero => exact ⟨start S, (Nat.zero_min _).symm⟩
  | succ t ih =>
    rw [show S.runSteps test (t+1) = S.tryNext test (S.runSteps test t) from
      Function.iterate_succ_apply' _ _ _]
    obtain ⟨v,e⟩ := S.tryNext_spec test supp ok ih.1
    rw [ih.2] at e
    exact ⟨v,by omega⟩

def System.runRank := S.runSteps test (Fintype.card κ)

theorem System.runRank_spec (supp : S.Supported J) (ok : test.Solves J) :
    (S.runRank test).1 = S.pcRank ∧
    Good S S.pcRank (S.runRank test).2 ∧
    Small (Fintype.card ι + Fintype.card κ) (S.runRank test).2 ∧
    (S.eval (S.runRank test).2.data).rank =
      S.pcRank * Block.volume (S.runRank test).2.sizes := by
  obtain ⟨⟨g,m⟩,eq⟩ := S.runSteps_spec test supp ok (Fintype.card κ)
  rw [min_eq_right (S.pcRank_le.mpr S.bounded_width)] at eq
  rw [eq] at g
  exact ⟨eq,g,m,le_antisymm ((S.pcRank_le (r := S.pcRank)).mp le_rfl _ _) g.high⟩

end Rigidity.E3.PC
