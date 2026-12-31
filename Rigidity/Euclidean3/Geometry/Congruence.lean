module

public import Rigidity.Euclidean3.Elimination.Torso

@[expose] public section

/-! Align two labelled finite point sets by successively reflecting across
perpendicular bisectors. No affine independence is needed for alignment. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V B : Finset (Fin n)} {v : Fin n}

abbrev sq := measureP (d := 3) 2

def ratio (a b x : Point 3) : ℝ := (sq x a - sq x b) / sq a b
def mirror (a b x : Point 3) : Point 3 := fun k => x k + ratio a b x * (a k - b k)

lemma sq_symm (a b : Point 3) : sq a b = sq b a := by
  unfold sq
  rw [measure_sq, measure_sq]
  apply sum_congr rfl
  intros
  ring

lemma sq_zero (a : Point 3) : sq a a = 0 := by simp [sq, measure_sq]

lemma sq_ne {a b : Point 3} (h : a ≠ b) : sq a b ≠ 0 := by
  unfold sq
  rw [measure_sq]
  intro hz
  apply h
  funext k
  have hk := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i => (a i - b i)^2) (by intros; positivity)).mp hz k (mem_univ k)
  nlinarith

lemma mirror_hit (a b : Point 3) : mirror a b a = b := by
  by_cases h : a = b
  · subst b
    ext k
    simp [mirror]
  have r : ratio a b a = -1 := by simp [ratio, sq_zero, sq_ne h]
  ext k
  simp [mirror, r]

lemma mirror_fix (a b x : Point 3) (e : sq x a = sq x b) : mirror a b x = x := by
  ext k
  simp [mirror, ratio, e]

lemma mirror_sq (a b x y : Point 3) : sq (mirror a b x) (mirror a b y) = sq x y := by
  by_cases h : a = b
  · subst b
    simp [mirror_fix]
  let t := ratio a b x - ratio a b y
  have ht : t * sq a b = sq x a - sq x b - (sq y a - sq y b) := by
    unfold t ratio
    rw [← sub_div,div_mul_cancel₀ _ (sq_ne h)]
  have id : sq (mirror a b x) (mirror a b y) =
      sq x y - t * (sq x a - sq x b - (sq y a - sq y b)) + t^2 * sq a b := by
    simp only [sq, measure_sq, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    dsimp [mirror,t]
    ring
  rw [id, ← ht]
  ring

lemma mirror_involutive (a b : Point 3) : Function.Involutive (mirror a b) := by
  by_cases e : a = b
  · subst b
    intro x
    simp [mirror_fix]
  have swap : mirror a b b = a := by
    have t : ratio a b b = 1 := by rw [ratio, sq_zero, sub_zero, sq_symm b, div_self (sq_ne e)]
    ext i
    simp [mirror, t]
  intro x
  have xa := mirror_sq a b x a
  have xb := mirror_sq a b x b
  rw [mirror_hit] at xa
  rw [swap] at xb
  have r : ratio a b (mirror a b x) = -ratio a b x := by
    rw [ratio, ratio, xa, xb, ← neg_div, neg_sub]
  ext i
  change mirror a b x i + ratio a b (mirror a b x) * (a i - b i) = x i
  rw [r]
  unfold mirror
  ring

def Preserves (T : Point 3 → Point 3) : Prop := ∀ x y, sq (T x) (T y) = sq x y

lemma align (V : Finset (Fin n)) (p q : Config n 3)
    (h : ∀ i ∈ V, ∀ j ∈ V, sq (p i) (p j) = sq (q i) (q j)) :
    ∃ T : Point 3 → Point 3, Preserves T ∧ Function.Bijective T ∧ ∀ i ∈ V, T (p i) = q i := by
  induction V using Finset.induction_on with
  | empty => exact ⟨id, fun _ _ => rfl, Function.bijective_id, by simp⟩
  | @insert a V ha ih =>
    obtain ⟨T,ht,bij,fit⟩ := ih fun i hi j hj =>
      h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    refine ⟨fun x => mirror (T (p a)) (q a) (T x), fun x y =>
      (mirror_sq _ _ _ _).trans (ht x y), (mirror_involutive _ _).bijective.comp bij, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mirror_hit _ _
    apply Eq.trans (mirror_fix _ _ _ _) (fit i hi)
    rw [ht, h i (mem_insert_of_mem hi) a (mem_insert_self _ _), fit i hi]


theorem ggr_univ (G : Graph n) :
    GGR G univ ↔ ∀ p : Config n 3, AlgebraicGeneric p → Global G 2 p := by
  constructor
  · intro h p hp q he
    obtain ⟨T,ht,bij,fit⟩ := align univ p q (h p hp q (fun i j e => he i j e.2.2))
    exact ⟨Equiv.ofBijective T bij,ht,fun i => fit _ (mem_univ i)⟩
  intro h p hp q he i _ j _
  exact ((h p hp q fun a b e => he a b ⟨mem_univ _,mem_univ _,e⟩).pair i j).symm

theorem GGR.fill_vertex (hg : GGR G V) (_hv : v ∈ V) : GGR (fill G {v}) (V.erase v) := by
  intro p hp q he
  have compat : ∀ i ∈ nbr G V v, ∀ j ∈ nbr G V v, sq (q i) (q j) = sq (p i) (p j) := by
    intro i hi j hj
    by_cases e : i = j
    · subst j
      simp only [sq_zero]
    exact (he i j ⟨nbr_subset hi, nbr_subset hj, e,
      .join (mem_singleton_self v) (.edge (mem_filter.mp hi).2.symm)
        (.edge (mem_filter.mp hj).2)⟩).symm
  obtain ⟨T,ht,_,fit⟩ := align _ q p compat
  let z : Config n 3 := fun i => if i = v then p v else T (q i)
  have eqv : Equivalent (restrict G V) 2 p z := by
    rintro a b ⟨ha,hb,e⟩
    change sq (p a) (p b) = sq (z a) (z b)
    by_cases h : a = v
    · subst a
      simp only [z, if_pos rfl, if_neg e.ne.symm, fit b (mem_filter.mpr ⟨hb,e⟩)]
    by_cases k : b = v
    · subst b
      simp only [z, if_pos rfl, if_neg h, fit a (mem_filter.mpr ⟨ha,e.symm⟩)]
    simp only [z,if_neg h,if_neg k,ht _ _]
    exact he a b ⟨mem_erase.mpr ⟨h,ha⟩,mem_erase.mpr ⟨k,hb⟩,e.ne,.edge e⟩
  intro a ha b hb
  obtain ⟨na,ma⟩ := mem_erase.mp ha
  obtain ⟨nb,mb⟩ := mem_erase.mp hb
  apply (hg p hp z eqv a ma b mb).trans
  change sq (z a) (z b) = _
  simpa only [z,if_neg na,if_neg nb] using
    (show sq (T (q a)) (T (q b)) = sq (q a) (q b) from ht _ _)

theorem GGR.torso (hg : GGR G V) (sub : B ⊆ V) : GGR (E3.torso G V B) B := by
  induction V using Finset.strongInductionOn generalizing G
  rename_i V ih
  by_cases eq : V ⊆ B
  · rw [Subset.antisymm sub eq,torso_self]
    exact hg
  obtain ⟨v,hv,nv⟩ := Finset.not_subset.mp eq
  have b : B ⊆ V.erase v := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction, sub hi⟩
  have hp : GGR (E3.torso G V (V.erase v)) (V.erase v) := by
    rw [torso_erase hv]
    exact hg.fill_vertex hv
  rw [← torso_torso b (erase_subset v V)]
  exact ih _ (erase_ssubset hv) hp b

end Rigidity.E3
