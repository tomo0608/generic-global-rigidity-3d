module

public import Rigidity.Euclidean3.Stress.KernelSection

@[expose] public section

/-! The stress equations form one rational polynomial system even
when some of the labels are inactive. -/
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 3} {M : StressMatrix n}

abbrev StressSlots (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ (Fin n × Fin 3)

def stressSystem (G : Graph n) (V : Finset (Fin n)) :
    Matrix (StressSlots n) (Fin n × Fin n) (Four.Poly n 3) :=
  .of fun s =>
    match s with
    | .inl (i,j) => Pi.single (j,i) 1 - Pi.single (i,j) 1
    | .inr (.inl (i,j)) => if i ∈ V ∧ j ∈ V ∧ (i = j ∨ G.Adj i j) then 0 else Pi.single (i,j) 1
    | .inr (.inr (.inl i)) => fun e => if e.1 = i then 1 else 0
    | .inr (.inr (.inr (i,k))) => fun e => if e.1 = i then X (e.2,k) else 0

def asMatrix (x : Fin n × Fin n → ℝ) : StressMatrix n := .of fun i j => x (i,j)

lemma stress_system_iff (x : Fin n × Fin n → ℝ) :
    (stressSystem G V).map (Four.evaluate p) *ᵥ x = 0 ↔ Stress G V p (asMatrix x) := by
  let t := (stressSystem G V).map (Four.evaluate p) *ᵥ x
  have e (i j) : t (.inl (i,j)) = x (j,i) - x (i,j) := by
    simp [t,mulVec,dotProduct,stressSystem,Pi.single_apply,sub_mul,ite_mul,sum_sub_distrib]
  have f (i j) : t (.inr (.inl (i,j))) =
      if i ∈ V ∧ j ∈ V ∧ (i = j ∨ G.Adj i j) then 0 else x (i,j) := by
    split <;> rename_i h <;> simp [t,mulVec,dotProduct,stressSystem,h,Pi.single_apply,ite_mul]
  have c (i) : t (.inr (.inr (.inl i))) = (asMatrix x *ᵥ (fun _ => 1)) i := by
    simp [t,mulVec,dotProduct,stressSystem,asMatrix,Fintype.sum_prod_type,ite_mul,apply_ite,
      sum_ite_irrel]
    rw [sum_comm]; simp
  have a (i k) : t (.inr (.inr (.inr (i,k)))) = (asMatrix x *ᵥ (fun j => p j k)) i := by
    simp [t,mulVec,dotProduct,stressSystem,asMatrix,Fintype.sum_prod_type,ite_mul,apply_ite,
      sum_ite_irrel,Four.evaluate,flat,mul_comm]
  change t = 0 ↔ _
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j => sub_eq_zero.mp ((e i j).symm.trans (congrFun h _)),
      fun i j nz => ?_,funext fun i => (c i).symm.trans (congrFun h _),
      fun k => funext fun i => (a i k).symm.trans (congrFun h _)⟩
    apply Classical.byContradiction; intro out
    have z := f i j
    rw [h,if_neg out] at z
    exact nz z.symm
  intro h
  funext s
  rcases s with ⟨i,j⟩|⟨i,j⟩|i|⟨i,k⟩
  · rw [e]
    exact sub_eq_zero.mpr (h.symm.apply i j)
  · rw [f]
    split
    · rfl
    rename_i out
    exact by_contra fun nz => out (h.support _ _ nz)
  · rw [c,h.constant]; rfl
  rw [a,h.coordinate]; rfl

theorem Stress.section_at (s : Stress G V p M) (hp : AlgebraicGeneric p) :
    ∃ N : Config n 3 → StressMatrix n, Continuous N ∧ N p = M ∧ ∀ q, Stress G V q (N q) := by
  let x : Fin n × Fin n → ℝ := fun e => M e.1 e.2
  obtain ⟨y,cy,h,z⟩ := kernel_section hp (stressSystem G V) x ((stress_system_iff x).mpr s)
  exact ⟨fun q => asMatrix (y q),continuous_matrix fun i j => (continuous_apply (i,j)).comp cy,
    by dsimp only; rw [h]; rfl,fun q => (stress_system_iff _).mp (z q)⟩

end Rigidity.E3
