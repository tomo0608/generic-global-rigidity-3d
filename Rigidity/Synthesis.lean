module

public import Rigidity.Converse
public import Rigidity.FourPeel

@[expose] public section

open Filter
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ} {x : Config n d}

theorem generic_local_iff_inf [Nonempty (Fin n)] (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) : Local G p x ↔ InfRigid G p x := by
  by_cases h : ∃ z : ℤ, p = z
  · obtain ⟨m,rfl⟩ := Four.integer_form hp h
    apply integer_local_iff m _ (Four.algebraic_of_pGeneric hx)
    by_contra! lt
    interval_cases m <;> (first | (norm_num at hp; done) | norm_num at hne)
  · have hs : ∀ z : ℤ, p ≠ z := fun z e => h ⟨z,e⟩
    exact (generic_local_nonint hp hs hx).trans (generic_infRigid_nonint hp hs hx).symm

theorem global_necessary_plane {x : Config n 2} (hn : 3 ≤ n) (hp : 1 < p)
    (hne : p ≠ 2) (hx : PGeneric p x) (h : Global G p x) :
    TwoConnected G ∧ Packs G 2 := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact ⟨plane_global_necessary hn hp hx h,
    ((generic_local_iff_inf hp hne hx).mp h.localRigidity).packs⟩

theorem integer_uniform (d : ℕ) [NeZero d] :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (n : ℕ) [NeZero n] (G : Graph n) (x : Config n d),
      AlgebraicGeneric x →
      (IndependentAt G ((m:ℝ)+1) x ↔ Forests G d) ∧
      (InfRigid G ((m:ℝ)+1) x ↔ Packs G d) ∧
      (Local G ((m:ℝ)+1) x ↔ Packs G d) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Four.eventually_good d)
  refine ⟨max M 2,?_⟩
  intro m hm n _ G x hx
  obtain ⟨h1,h2⟩ := max_le_iff.mp hm
  exact ⟨Four.good_independent (hM m h1) hx,Four.good_rigidity (hM m h1) hx,
    (integer_local_iff m h2 hx).trans (Four.good_rigidity (hM m h1) hx)⟩

open Matrix in
theorem kills_of_full {g h : Slot G d → ℝ} (kill : Kills g)
    (hg : FullRows g) (hh : FullRows h) : Kills h := by
  obtain ⟨W,hw⟩ := hg
  apply kills_transfer kill hw
  apply isUnit_iff_ne_zero.mp
  apply (test W h).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨u,rfl⟩ := fullRows_iff_surjective.mp hh y
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((test W g).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hw))
  obtain ⟨v,hv⟩ := surj (rate g u)
  let w : Config n d := fun i k => ∑ f, W f i k * v f
  have eval (z : Slot G d → ℝ) : (test W z).mulVec v = rate z w := by
    funext e
    simp only [Matrix.mulVec, dotProduct, test, Matrix.of_apply, rate, diff, w,
      ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [eval] at hv
  refine ⟨v,?_⟩
  rw [eval]
  funext e
  simp only [rate,same_rates kill w u hv]

theorem rigid_of_independence
    (suff : ∀ H : Graph n, Forests H d → IndependentAt H p x)
    (ht : Packs G d) : InfRigid G p x := by
  obtain ⟨H,le,g,hg,kill⟩ := tree_weights ht
  exact InfRigid.mono (H := H) (kills_of_full kill hg (suff H (necessary_forests hg))) le

theorem integer_three_of_independence
    (suff : ∀ {n : ℕ}, 0 < n → ∀ (G : Graph n) (m : ℕ), 2 ≤ m →
      ∀ x : Config n 3, AlgebraicGeneric x → Forests G 3 → IndependentAt G ((m:ℝ)+1) x)
    :
    Targets.IntegerThree := by
  intro n hn G m hm x hx
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have iff : InfRigid G ((m:ℝ)+1) x ↔ Packs G 3 := ⟨InfRigid.packs,rigid_of_independence (fun H => suff hn H m hm x hx)⟩
  exact ⟨⟨necessary_forests,suff hn G m hm x hx⟩,iff,(integer_local_iff m hm hx).trans iff⟩

end Rigidity
