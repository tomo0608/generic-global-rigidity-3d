module

public import Rigidity.Density

@[expose] public section

noncomputable section
open Function Filter Topology Set
open scoped Classical
namespace Rigidity

theorem MultiAffine.scale {ι : Type} [DecidableEq ι] {P : (ι → ℝ) → ℝ}
    (h : MultiAffine P) (c : ι → ℝ) : MultiAffine (fun u => P fun i => c i * u i) := by
  intro u i
  let v := fun j => c j * u j
  have eq (b : ℝ) : (fun j => c j * update u i b j) = update v i (c i * b) := by
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [v,hji]
  have aff (b : ℝ) : P (update v i b) =
      P (update v i 0) + b * (P (update v i 1) - P (update v i 0)) := by
    simpa using h (update v i b) i
  dsimp only
  rw [eq,eq,mul_zero,mul_one]
  change P v = _
  rw [h v i, aff (c i)]
  unfold v
  ring

variable {n d : ℕ} {G : Graph n} {p : ℝ}

theorem weights_ray {x v : Config n d} (i : Slot G d)
    (hn : diff v i ≠ 0) {t : ℝ} (ht : -(diff x i / diff v i) < t) :
    weights G p (ray x v t) i =
      weights G p v i * (t - -(diff x i / diff v i)) ^ (p-1) := by
  have pos := sub_pos.mpr ht
  have e : diff (ray x v t) i = diff v i * (t - -(diff x i / diff v i)) := by
    rw [diff_ray,sub_neg_eq_add,mul_add,mul_div_cancel₀ _ hn]
    ring
  unfold weights
  rw [e, abs_mul, abs_of_pos pos, Real.mul_rpow
    (abs_nonneg _) pos.le, mul_assoc]
  by_cases h : diff v i < 0
  · rw [if_pos h, if_pos (mul_neg_of_neg_of_pos h pos)]
  · rw [if_neg h, if_neg (not_lt_of_ge (mul_nonneg (le_of_not_gt h) pos.le))]

theorem weights_ne {v : Config n d} (i : Slot G d) (h : diff v i ≠ 0) :
    weights G p v i ≠ 0 := by
  apply mul_ne_zero
  · split <;> norm_num
  exact (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne'

/-- Density version of the nonintegral specialization theorem. -/
theorem dense_specialization {P : (Slot G d → ℝ) → ℝ} (h : MultiAffine P)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) {a} (ha : P a ≠ 0) :
    Dense {x : Config n d | P (weights G p x) ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨x,hx,v,hv,hpos,hinj⟩ := ray_in_open ho hne G
  let r (i : Slot G d) := -(diff x i / diff v i)
  let c := weights G p v
  have h0 (i) : r i < 0 := neg_neg_of_pos (hpos i)
  have ne : P (fun i => c i * (a i / c i)) ≠ 0 := by
    have eq : (fun i => c i * (a i / c i)) = a :=
      funext fun i => mul_div_cancel₀ _ (weights_ne i (hv i))
    rwa [eq]
  have hs' : ∀ z : ℤ, p-1 ≠ (z : ℝ) := by
    intro z e
    apply hs (z+1)
    push_cast
    linarith
  have freq := (h.scale c).line_nonvanishing hs' r hinj (a := fun i => a i / c i) ne 0 h0
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ray x v t ∈ U :=
    ((ray_cont x v).continuousAt (x := 0)).preimage_mem_nhds (ho.mem_nhds (by simpa))
  have ev' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, r i < t :=
    eventually_all.mpr fun i => lt_mem_nhds (h0 i)
  obtain ⟨t,ht,hu,hl⟩ := (freq.and_eventually (ev.and ev')).exists
  refine ⟨ray x v t,hu,?_⟩
  change P (weights G p (ray x v t)) ≠ 0
  have eq : weights G p (ray x v t) = fun i => c i * (t-r i)^(p-1) :=
    funext fun i => weights_ray i (hv i) (hl i)
  rwa [eq]

theorem dense_independent (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hf : Forests G d) :
    Dense {x : Config n d | IndependentAt G p x} := by
  obtain ⟨a,W,ha⟩ := forest_formal hf
  exact (dense_specialization (test_multi W) hs ha).mono fun x hx => ⟨W,hx⟩

theorem nonintegral_independence (hs : ∀ z : ℤ, p ≠ (z : ℝ)) :
    (∃ x : Config n d, IndependentAt G p x) ↔ Forests G d := by
  constructor
  · exact fun ⟨_,h⟩ => necessary_forests h
  · exact fun h => (dense_independent hs h).nonempty

end Rigidity
