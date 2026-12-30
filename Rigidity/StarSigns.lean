import Rigidity.StarLift
noncomputable section
namespace Rigidity.Star
variable {R : Type} [Field R]

theorem scale_certificate (g h : Kept → Direction R) (c : Fin 5 → R)
    (hc : ∀ i, c i ≠ 0) (eq : ∀ j i k, g j i k = c i * h j i k) :
    (certificate g).det ≠ 0 ↔ (certificate h).det ≠ 0 := by
  apply rescale_iff _ _ (fun i => c 0 * c (third i.val.1) * c (fourth i.val.1) *
    c (left i.val.1) * c (right i.val.1))
  · intro i
    repeat' first | apply mul_ne_zero | exact hc _
  · intro i j
    simp only [certificate,Matrix.of_apply,signature,triple,eq]
    ring

def flip (s : Pattern) (r : Fin 5 → Bool) : Pattern := fun i k => xor (r i) (s i k)

theorem flip_certificate (m : ℕ) (s : Pattern) (r : Fin 5 → Bool)
    (a : Direction R) (z : Tests) :
    (certificate (tests m (flip s r) a z)).det ≠ 0 ↔
      (certificate (tests m s a z)).det ≠ 0 := by
  apply scale_certificate _ _ (fun i => if r i then (-1:R) else 1)
  · intro i
    split <;> simp
  · intro j i k
    cases hr : r i <;> cases hs : s i k <;> simp [tests,power,flip,hr,hs]

theorem normalize_certificate (m : ℕ) (s : Pattern) (a : Direction R) (z : Tests) :
    ∃ t : Pattern, (∀ i, t i 0 = false) ∧
      ((certificate (tests m t a z)).det ≠ 0 ↔ (certificate (tests m s a z)).det ≠ 0) := by
  refine ⟨flip s (fun i => s i 0),?_,flip_certificate ..⟩
  intro i
  simp [flip]

theorem column_certificate (g h : Kept → Direction R) (c : Fin 3 → R)
    (hc : ∀ k, c k ≠ 0) (eq : ∀ j i k, g j i k = c k * h j i k) :
    (certificate g).det ≠ 0 ↔ (certificate h).det ≠ 0 := by
  apply rescale_iff _ _ (fun i => c 0 * c 1 * c 2 * c i.val.2.1 * c i.val.2.2)
  · intro i
    repeat' first | apply mul_ne_zero | exact hc _
  · intro i j
    simp only [certificate,Matrix.of_apply,signature,triple,eq]
    ring

theorem normalize_both (m : ℕ) (s : Pattern) (a : Direction R) (z : Tests) :
    ∃ t : Pattern, (∀ i, t i 0 = false) ∧ (∀ k, t 0 k = false) ∧
      ((certificate (tests m t a z)).det ≠ 0 ↔ (certificate (tests m s a z)).det ≠ 0) := by
  obtain ⟨u,hu,e⟩ := normalize_certificate m s a z
  refine ⟨fun i k => xor (u 0 k) (u i k),fun i => by simp [hu],fun k => by simp,?_⟩
  refine Iff.trans ?_ e
  apply column_certificate _ _ (fun k => if u 0 k then (-1:R) else 1)
  · intro k
    split <;> simp
  · intro j i k
    cases hr : u 0 k <;> cases hs : u i k <;> simp [tests,power,hr,hs]
end Rigidity.Star
