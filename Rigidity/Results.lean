module

public import Rigidity.FourGeneric
public import Rigidity.Isometry

@[expose] public section

noncomputable section
open Filter Topology
namespace Rigidity
variable {n d : ℕ} {p : ℝ} {G : Graph n} {x : Config n d}

def IsolatedAt (G : Graph n) (p : ℝ) (x : Config n d) (o : Fin n) :=
  ∃ U : Set (Config n d), IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, Equivalent G p x y → y o = x o → y = x

theorem local_iff_isolated (hp : 1 < p) (hne : p ≠ 2) (o : Fin n) :
    Local G p x ↔ IsolatedAt G p x o := by
  refine ⟨fun h => h.isolated hp hne o,?_⟩
  rintro ⟨U,ho,hx,hu⟩
  let A := fun y : Config n d => fun i => y i + (x o - y o)
  have ca : Continuous A := by unfold A; fun_prop
  refine ⟨A ⁻¹' U,ho.preimage ca,?_,?_⟩
  · have e : A x = x := by funext i; simp [A]
    exact Set.mem_preimage.mpr (e.symm ▸ hx : A x ∈ U)
  intro y hy eq
  have he : A y = x := by
    apply hu _ hy _ (by simp [A])
    intro i j hij
    rw [eq i j hij]
    simp [measureP,A]
  refine ⟨Equiv.addRight (y o - x o),fun a b => by simp [measureP],?_⟩
  intro i
  change x i + (y o - x o) = y i
  have h : y i + (x o - y o) = x i := congrFun he i
  rw [← h]
  abel

theorem noninteger_results [Nonempty (Fin n)] (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hx : PGeneric p x) :
    (IndependentAt G p x ↔ Forests G d) ∧ (InfRigid G p x ↔ Packs G d) ∧
    (Packs G d → Local G p x) :=
  ⟨generic_independent_nonint hp hs hx, generic_infRigid_nonint hp hs hx,
    generic_local_of_packs hp hs hx⟩

theorem integer_three_eventual (n : ℕ) [NeZero n] :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (G : Graph n) (x : Config n 3), AlgebraicGeneric x →
      (IndependentAt G ((m:ℝ)+1) x ↔ Forests G 3) ∧
      (InfRigid G ((m:ℝ)+1) x ↔ Packs G 3) ∧
      (Packs G 3 → Local G ((m:ℝ)+1) x) :=
  Four.uniform_integer 3

namespace Targets
def PlaneGlobal : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (G : Graph n) (p : ℝ), 1 < p → p ≠ 2 →
    ∀ x : Config n 2, PGeneric p x →
    (Global G p x ↔ TwoConnected G ∧ Redundant G 2)

def IntegerThree : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (G : Graph n) (m : ℕ), 2 ≤ m →
    ∀ x : Config n 3, AlgebraicGeneric x →
      (IndependentAt G ((m:ℝ)+1) x ↔ Forests G 3) ∧
      (InfRigid G ((m:ℝ)+1) x ↔ Packs G 3) ∧
      (Local G ((m:ℝ)+1) x ↔ Packs G 3)

def NonintegerLocal : Prop :=
  ∀ {n d : ℕ}, 0 < n → 0 < d → ∀ (G : Graph n) (p : ℝ), 1 < p →
    (∀ z : ℤ, p ≠ (z : ℝ)) → ∀ x : Config n d, PGeneric p x →
    (Local G p x ↔ Packs G d)
end Targets
end Rigidity
