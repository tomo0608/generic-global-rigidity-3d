module

public import Rigidity.FourPeel
public import Rigidity.Converse

@[expose] public section

noncomputable section
open Function Filter Topology Set
open scoped Classical
namespace Rigidity.Four
variable {n d : ℕ} {G H : Graph n} {x : Config n d} {p : ℝ}

def RegularGeneric (p : ℝ) (x : Config n d) : Prop :=
  (PGeneric p x ∧ ∀ z : ℤ, p ≠ z) ∨ (AlgebraicGeneric x ∧ ∃ m : ℕ, p = (m:ℝ)+1)

lemma regular_generic (hp : 1 < p) (hx : PGeneric p x) : RegularGeneric p x := by
  by_cases h : ∃ z : ℤ, p = z
  · exact .inr ⟨algebraic_of_pGeneric hx,integer_form hp h⟩
  · exact .inl ⟨hx,fun z hz => h ⟨z,hz⟩⟩

lemma strict_of_regular (hx : RegularGeneric p x) (i : Slot G d) : diff x i ≠ 0 :=
  hx.elim (fun h => h.1.strict i) (fun h => strict_generic h.1 i)

lemma independent_near (hp : 1 < p) (hx : RegularGeneric p x) (H : Graph n) :
    ∀ᶠ y in 𝓝 x, IndependentAt H p y → IndependentAt H p x := by
  rcases hx with ⟨hx,hs⟩ | ⟨hx,m,rfl⟩
  · exact Eventually.of_forall fun _ h => (generic_independent_nonint hp hs hx).mpr (necessary_forests h)
  have ev : ∀ᶠ y in 𝓝 x, ∀ i : Slot H d, signs H m y i = signs H m x i := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_gt_of_ne (strict_generic hx i) with h | h
    · filter_upwards [(diff_cont i).continuousAt.eventually (gt_mem_nhds h)] with y hy
      change diff y i < 0 at hy
      simp [signs,h,hy]
    · filter_upwards [(diff_cont i).continuousAt.eventually (lt_mem_nhds h)] with y hy
      change 0 < diff y i at hy
      simp [signs,not_lt_of_ge h.le,not_lt_of_ge hy.le]
  filter_upwards [ev] with y hy hi
  apply generic_independent_of_witness m hx y
  rw [← funext hy,← weights_integer]
  exact hi


/-- The neighborhood rank bound only needs the chamber of the actual configuration. -/
theorem local_iff_inf (hp : 1 < p) (hne : p ≠ 2) (o : Fin n) (hx : RegularGeneric p x) :
    Local G p x ↔ InfRigid G p x := by
  refine ⟨?_,fun hr => hr.localRigidity hp (strict_of_regular hx) o⟩
  intro h
  apply h.infRigid_of_regular hp hne (strict_of_regular hx)
  have ev : ∀ᶠ y in 𝓝 x, ∀ J : Graph n, IndependentAt J p y → IndependentAt J p x :=
    eventually_all.mpr (independent_near hp hx)
  filter_upwards [ev] with y hy
  exact rank_le_of_transfer fun J _ => hy J

theorem necessary_local [NeZero n] (hp : 1 < p) (hne : p ≠ 2)
    (hx : PGeneric p x) (h : Local G p x) : Packs G d :=
  ((local_iff_inf hp hne 0 (regular_generic hp hx)).mp h).packs

def Characterization (G : Graph n) (p : ℝ) (x : Config n d) : Prop :=
  (IndependentAt G p x ↔ Forests G d) ∧
  (InfRigid G p x ↔ Packs G d) ∧ (Local G p x ↔ Packs G d)

theorem good_integer [NeZero n] [NeZero d] {m : ℕ} (hm : 2 ≤ m) (hi : Good d m)
    (hx : AlgebraicGeneric x) : Characterization G ((m:ℝ)+1) x :=
  ⟨good_independent hi hx,good_rigidity hi hx,
    (integer_local_iff m hm hx).trans (good_rigidity hi hx)⟩

/-- One fixed finite exceptional set of integers works simultaneously for every graph. -/
theorem cofinite_dimension (d : ℕ) [NeZero d] :
    ∃ M : ℕ, ∀ p : ℝ, 1 < p → p ≠ 2 → (∀ m : ℕ, 2 ≤ m → m < M → p ≠ (m:ℝ)+1) →
      ∀ (n : ℕ) [NeZero n] (G : Graph n) (x : Config n d), PGeneric p x →
        Characterization G p x := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_good d)
  refine ⟨M,?_⟩
  intro p hp hne h n _ G x hx
  rcases regular_generic hp hx with ⟨_,hs⟩|⟨ha,m,rfl⟩
  · exact ⟨generic_independent_nonint hp hs hx,generic_infRigid_nonint hp hs hx,
      generic_local_nonint hp hs hx⟩
  · have hm : 2 ≤ m := by
      by_contra! lt
      interval_cases m <;> (first | (norm_num at hp; done) | norm_num at hne)
    exact good_integer hm (hM m (le_of_not_gt (fun l => h m hm l rfl))) ha

theorem dimension_four :
    ∃ M : ℕ, ∀ p : ℝ, 1 < p → p ≠ 2 → (∀ m : ℕ, 2 ≤ m → m < M → p ≠ (m:ℝ)+1) →
      ∀ (n : ℕ) [NeZero n] (G : Graph n) (x : Config n 4), PGeneric p x →
        (IndependentAt G p x ↔ Forests G 4) ∧
        (InfRigid G p x ↔ Packs G 4) ∧ (Local G p x ↔ Packs G 4) :=
  cofinite_dimension 4

theorem integer_exact [NeZero n] {m : ℕ} (hm : 2 ≤ m) (hx : AlgebraicGeneric x) :
    Local G ((m:ℝ)+1) x ↔ pinPolynomial 0 m (signs G m x) ≠ 0 :=
  (integer_local_iff m hm hx).trans (generic_infRigid_iff 0 m hx)

end Rigidity.Four
