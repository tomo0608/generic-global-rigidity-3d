import Rigidity.StarTensor
open Polynomial Finset
noncomputable section
namespace Rigidity.Star
variable {n d m : ℕ}

def fibers (c : Fin n → Fin d) (k : Fin d) (i : Fin n) : Bool := decide (c i = k)

lemma fibers_injective : Function.Injective (fibers (n := n) (d := d)) := by
  intro c b h
  funext i
  have t := congrFun (congrFun h (b i)) i
  simpa [fibers] using t

lemma tensor_fibers (a : Fin n → ℝ) (c : Fin n → Fin d) (z : Point d) :
    tensor (fun s y => eval y (family m a s)) (fibers c) z =
      ∏ i, (z (c i) - a i)^m := by
  rw [← prod_fiberwise univ c]
  apply prod_congr rfl
  intro k _
  unfold family
  simp only [eval_prod]
  rw [prod_filter]
  apply prod_congr rfl
  intro i _
  simp only [fibers,decide_eq_true_eq]
  split
  · rename_i h
    simp [h]
  · simp

theorem explicit_interpolation (n d m : ℕ) (hm : 2^(n-1) ≤ m) :
    Four.Interpolates (Fin n) d m := by
  obtain ⟨a,ha⟩ := independent_family n m hm
  have li := (tensor_independent (eval_independent ha) d).comp
    (fibers (n := n) (d := d)) fibers_injective
  obtain ⟨z,hz⟩ := sample_basis li
  let x : Fin n → Point d := fun i _ => -a i
  let y : Four.Choice (Fin n) d → Point d := fun c k => -z c k
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  refine ⟨x,y,?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  have eq : (Four.samples m x y).col =
      fun i j => tensor (fun s t => eval t (family m a s)) (fibers j) (z i) := by
    funext i j
    rw [tensor_fibers]
    simp [Matrix.col,Four.samples,x,y,sub_eq_add_neg,add_comm]
  rw [eq]
  exact hz

theorem good_of_bound (d m : ℕ) (hm : 2^(2*d-2) ≤ m) : Four.Good d m := by
  intro t ht
  apply explicit_interpolation
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t-1 ≤ 2*d-2)).trans hm

theorem integer_bound [NeZero n] [NeZero d] (G : Graph n) (hm : 2 ≤ m)
    (hb : 2^(2*d-2) ≤ m) {x : Config n d} (hx : AlgebraicGeneric x) :
    (IndependentAt G ((m:ℝ)+1) x ↔ Forests G d) ∧
    (InfRigid G ((m:ℝ)+1) x ↔ Packs G d) ∧
    (Local G ((m:ℝ)+1) x ↔ Packs G d) := by
  have h := good_of_bound d m hb
  exact ⟨Four.good_independent h hx,Four.good_rigidity h hx,
    (integer_local_iff m hm hx).trans (Four.good_rigidity h hx)⟩

theorem integer_three_large [NeZero n] (G : Graph n) (hm : 16 ≤ m)
    {x : Config n 3} (hx : AlgebraicGeneric x) :
    (IndependentAt G ((m:ℝ)+1) x ↔ Forests G 3) ∧
    (InfRigid G ((m:ℝ)+1) x ↔ Packs G 3) ∧
    (Local G ((m:ℝ)+1) x ↔ Packs G 3) :=
  integer_bound G (by omega) hm hx

theorem integer_three_iff_small :
    Targets.IntegerThree ↔
      ∀ {n : ℕ}, 0 < n → ∀ (G : Graph n) (m : ℕ), 2 ≤ m → m ≤ 15 →
        ∀ x : Config n 3, AlgebraicGeneric x → Forests G 3 →
          IndependentAt G ((m:ℝ)+1) x := by
  constructor
  · intro h n hn G m hm _ x hx
    exact (h hn G m hm x hx).1.mpr
  · intro h
    apply integer_three_of_independence
    intro n hn G m hm x hx
    by_cases hi : m ≤ 15
    · exact h hn G m hm hi x hx
    · haveI : NeZero n := ⟨hn.ne'⟩
      exact (integer_three_large G (m := m) (by omega) hx).1.mpr
end Rigidity.Star
