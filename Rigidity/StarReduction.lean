import Rigidity.StarOrbit
import Rigidity.StarFull
noncomputable section
namespace Rigidity.Star

def Witness (m : ℕ) (s : Pattern) :=
  ∃ (F : Type) (_ : Field F) (b : Direction F) (z : Tests),
    (certificate (tests m s b z)).det ≠ 0

lemma witness_sign {m : ℕ} {s : Pattern} (h : Witness m s)
    (u : Fin 5 → Bool) (v : Fin 3 → Bool) :
    Witness m (fun i k => xor (u i) (xor (v k) (s i k))) := by
  obtain ⟨F,f,b,z,hb⟩ := h
  let t : Pattern := fun i k => xor (v k) (s i k)
  have ht : (fun i k => xor (u i) (xor (v k) (s i k))) = flip t u := rfl
  rw [ht]
  refine ⟨F,f,b,z,?_⟩
  apply (flip_certificate m t u b z).mpr
  refine (column_certificate _ _ (fun k => if v k then (-1:F) else 1) ?_ ?_).mpr hb
  · intro k
    cases hv : v k <;> simp [hv]
  · intro j i k
    cases hr : v k <;> cases hs : s i k <;> simp [tests,power,t,hr,hs]

theorem witness_orbit {m : ℕ} (h : ∀ r, Witness m (representative r)) (s : Pattern) :
    ∃ (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 3)),
      Witness m (fun i k => s (p i) (q k)) := by
  obtain ⟨r,p,q,u,v,e⟩ := six_orbits s
  refine ⟨p.symm,q.symm,?_⟩
  simpa only [e,Equiv.apply_symm_apply] using
    witness_sign (h r) (fun i => u (p.symm i)) (fun k => v (q.symm k))

lemma generic_permute {x : Config 5 3} (hx : AlgebraicGeneric x)
    (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 3)) :
    AlgebraicGeneric (permute p q x) :=
  AlgebraicIndependent.comp hx (p.prodCongr q) (p.prodCongr q).injective

lemma from_value {R : Type} [Field R] {m : ℕ} {s : Pattern} {z : Tests} {x : Direction R}
    (h : value m s z x ≠ 0) (a b g : Direction R) (hg : full g a b ≠ 0) :
    ∃ y, full (power m s x y) a b ≠ 0 := by
  obtain ⟨j,hj⟩ := full_transfer (g := tests m s x z) h a b g hg
  exact ⟨fun k => (z j k : R),hj⟩

theorem six_suffice {m : ℕ} (h : ∀ r, Witness m (representative r)) (s : Pattern)
    {x : Config 5 3} (hx : AlgebraicGeneric x) (a b g : Direction ℝ) (hg : full g a b ≠ 0) :
    ∃ y, full (power m s x y) a b ≠ 0 := by
  obtain ⟨p,q,F,f,c,z,hc⟩ := witness_orbit h s
  have hv := generic_certificate hc (generic_permute hx p q)
  have hp : full (permute p q g) (permute p q a) (permute p q b) ≠ 0 := by
    rw [← abs_ne_zero,full_permute]
    exact abs_ne_zero.mpr hg
  obtain ⟨y,hy⟩ := from_value hv _ _ _ hp
  refine ⟨y ∘ q.symm,?_⟩
  rw [← abs_ne_zero,← full_permute p q]
  apply abs_ne_zero.mpr
  have eq : permute p q (power m s x (y ∘ q.symm)) =
      power m (fun i k => s (p i) (q k)) (permute p q x) y := by
    funext i k
    simp [permute,power]
  rw [eq]
  exact hy

def anchored (a : Fin 4 → Fin 3 → ℝ) : Direction ℝ := Fin.cons 0 a

lemma relative_anchored (a : Fin 4 → Fin 3 → ℝ) : relative (anchored a) = a := by
  funext i k
  simp [relative,anchored]

theorem six_velocity {m : ℕ} (h : ∀ r, Witness m (representative r)) (s : Pattern)
    {x : Config 5 3} (hx : AlgebraicGeneric x) (a b : Fin 4 → Fin 3 → ℝ)
    (g : Direction ℝ) (hg : form g (velocityRow g a) (velocityRow g b) ≠ 0) :
    ∃ y, let d := power m s x y
         form d (velocityRow d a) (velocityRow d b) ≠ 0 := by
  have e (d : Direction ℝ) : full d (anchored a) (anchored b) =
      form d (velocityRow d a) (velocityRow d b) := by rw [full_eq,relative_anchored,relative_anchored]
  rw [← e] at hg
  obtain ⟨y,hy⟩ := six_suffice h s hx _ _ _ hg
  rw [e] at hy
  exact ⟨y,hy⟩

theorem six_four {m : ℕ} (h : ∀ r, Witness m (representative r)) (s : Pattern)
    {x : Config 5 3} (hx : AlgebraicGeneric x) (a : Fin 3 → Fin 3 → ℝ)
    (q : Quad ℝ) (hq : (fourMat q a).det ≠ 0) :
    ∃ y, (fourMat (firstFour (power m s x y)) a).det ≠ 0 := by
  let z : Direction ℝ := Fin.snoc q (fun _ => 1)
  have eq : firstFour z = q := by funext i; simp [firstFour,z]
  have nz : form z (velocityRow z extra) (velocityRow z (pad a)) ≠ 0 := by
    rw [pad_det,eq]
    apply mul_ne_zero _ hq
    change z (Fin.last 4) 0 ≠ 0
    rw [show z (Fin.last 4) = (fun _ => 1) from Fin.snoc_last _ _]
    exact one_ne_zero
  obtain ⟨y,hy⟩ := six_velocity h s hx extra (pad a) z nz
  dsimp only at hy
  rw [pad_det] at hy
  exact ⟨y,(mul_ne_zero_iff.mp hy).2⟩
end Rigidity.Star
