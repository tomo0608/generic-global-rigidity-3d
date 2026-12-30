import Rigidity.StarCertificate
open Matrix MvPolynomial Function
noncomputable section
namespace Rigidity.Star

abbrev Pattern := Fin 5 → Fin 3 → Bool
abbrev Tests := Kept → Fin 3 → ℤ
abbrev Place := Fin 5 × Fin 3

def power {R : Type} [CommRing R] (m : ℕ) (s : Pattern) (a : Direction R)
    (z : Fin 3 → R) : Direction R :=
  fun i k => (if s i k then (-1:R) else 1) * (z k - a i k)^m

def tests {R : Type} [CommRing R] (m : ℕ) (s : Pattern) (a : Direction R)
    (z : Tests) : Kept → Direction R := fun j => power m s a (fun k => (z j k : R))

def entries {R : Type} [CommRing R] (g : Kept → Direction R) : Matrix Kept Kept R :=
  Matrix.of fun i j =>
    triple (g j 0) (g j (third i.val.1)) (g j (fourth i.val.1)) *
      g j (left i.val.1) i.val.2.1 * g j (right i.val.1) i.val.2.2

lemma map_entries {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (m : ℕ) (s : Pattern) (a : Direction R) (z : Tests) :
    f (entries (tests m s a z)).det =
      (entries (tests m s (fun i k => f (a i k)) z)).det := by
  have h (j i k) : f (tests m s a z j i k) =
      tests m s (fun i k => f (a i k)) z j i k := by
    simp [tests,power,apply_ite f]
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp only [entries,Matrix.map_apply,Matrix.of_apply,triple,map_mul,map_add,map_sub,h]

def polynomial (m : ℕ) (s : Pattern) (z : Tests) : MvPolynomial Place ℤ :=
  (entries (tests m s (fun i k => X (i,k)) z)).det

theorem specialize {R : Type} [CommRing R] (m : ℕ) (s : Pattern) (z : Tests)
    (a : Direction R) :
    eval₂Hom (Int.castRingHom R) (fun t : Place => a t.1 t.2) (polynomial m s z) =
      (entries (tests m s a z)).det := by
  unfold polynomial
  rw [map_entries]
  simp only [eval₂Hom_X']

lemma as_certificate {R : Type} [Field R] (g : Kept → Direction R) :
    entries g = certificate g := by ext i j; rfl

def value {R : Type} [Field R] (m : ℕ) (s : Pattern) (z : Tests) (a : Direction R) : R :=
  (certificate (tests m s a z)).det

theorem specialize_cert {R : Type} [Field R] (m : ℕ) (s : Pattern) (z : Tests)
    (a : Direction R) :
    eval₂Hom (Int.castRingHom R) (fun t : Place => a t.1 t.2) (polynomial m s z) =
      value m s z a := by
  rw [value,specialize,as_certificate]

theorem generic_certificate {F : Type} [Field F] {m : ℕ} {s : Pattern} {z : Tests}
    {b : Direction F} (hb : (certificate (tests m s b z)).det ≠ 0)
    {a : Config 5 3} (ha : AlgebraicGeneric a) :
    value m s z a ≠ 0 := by
  have nz : polynomial m s z ≠ 0 := by
    intro e
    apply hb
    have q := specialize m s z b
    rw [e,map_zero,as_certificate] at q
    exact q.symm
  let f := MvPolynomial.map (Int.castRingHom ℚ) (σ := Place)
  have inj : Injective f := MvPolynomial.map_injective _ (by
    intro i j h
    exact Int.cast_injective (α := ℚ) h)
  have g : Injective (aeval (flat a) : MvPolynomial Place ℚ →ₐ[ℚ] ℝ) := ha
  have n : aeval (flat a) (f (polynomial m s z)) ≠ (0:ℝ) := by
    intro eq
    apply nz
    apply inj
    apply g
    simpa using eq
  have eq : eval₂Hom (Int.castRingHom ℝ) (flat a) =
      (aeval (flat a) : MvPolynomial Place ℚ →ₐ[ℚ] ℝ).toRingHom.comp f := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i
      simp [f]
  have e := specialize_cert (R := ℝ) m s z a
  have he := DFunLike.congr_fun eq (polynomial m s z)
  intro h
  apply n
  exact he.symm.trans (e.trans h)

lemma restrict_generic {n : ℕ} {x : Config n 3} (hx : AlgebraicGeneric x)
    {u : Fin 5 → Fin n} (hu : Injective u) : AlgebraicGeneric (x ∘ u) := by
  exact AlgebraicIndependent.comp hx (fun t : Place => (u t.1,t.2))
    (fun _ _ h => Prod.ext (hu (congrArg Prod.fst h)) (Prod.mk.inj h).2)

theorem transfers_value {R : Type} [Field R] {m : ℕ} {s : Pattern} {z : Tests}
    {a : Direction R} (h : value m s z a ≠ 0) :
    (∀ (v : Fin 3 → Fin 3 → R) (q : Quad R), (fourMat q v).det ≠ 0 →
      ∃ j, (fourMat (firstFour (tests m s a z j)) v).det ≠ 0) ∧
    (∀ (v w : Fin 4 → Fin 3 → R) (q : Direction R),
      form q (velocityRow q v) (velocityRow q w) ≠ 0 →
      ∃ j, let g := tests m s a z j
           form g (velocityRow g v) (velocityRow g w) ≠ 0) :=
  certificate_transfers (g := tests m s a z) h

theorem generic_five {F : Type} [Field F] {m : ℕ} {s : Pattern} {z : Tests}
    {b : Direction F} (hb : (certificate (tests m s b z)).det ≠ 0)
    {n : ℕ} {x : Config n 3} (hx : AlgebraicGeneric x)
    {u : Fin 5 → Fin n} (hu : Injective u)
    (v w : Fin 4 → Fin 3 → ℝ) (q : Direction ℝ)
    (hq : form q (velocityRow q v) (velocityRow q w) ≠ 0) :
    ∃ y : Point 3, let g := power m s (x ∘ u) y;
                    form g (velocityRow g v) (velocityRow g w) ≠ 0 := by
  obtain ⟨j,hj⟩ := (transfers_value (generic_certificate hb (restrict_generic hx hu))).2 v w q hq
  exact ⟨fun k => (z j k : ℝ),hj⟩

lemma extend_four {n : ℕ} (hn : 4 < n) {u : Fin 4 → Fin n} (hu : Injective u) :
    ∃ t : Fin 5 → Fin n, Injective t ∧ ∀ i, t i.castSucc = u i := by
  have ns : ¬ Surjective u := by
    intro h
    have := Fintype.card_le_of_surjective u h
    simp at this
    omega
  unfold Surjective at ns
  push_neg at ns
  obtain ⟨j,hj⟩ := ns
  refine ⟨Fin.snoc u j,?_,fun i => by simp⟩
  intro i k
  induction i using Fin.lastCases <;> induction k using Fin.lastCases
  · exact fun _ => rfl
  · simp only [Fin.snoc_last,Fin.snoc_castSucc]; exact fun e => (hj _ e.symm).elim
  · simp only [Fin.snoc_last,Fin.snoc_castSucc]; exact fun e => (hj _ e).elim
  · simpa using fun h => hu h

theorem generic_four {F : Type} [Field F] {m : ℕ} {s : Pattern} {z : Tests}
    {b : Direction F} (hb : (certificate (tests m s b z)).det ≠ 0)
    {n : ℕ} (hn : 4 < n) {x : Config n 3} (hx : AlgebraicGeneric x)
    {u : Fin 4 → Fin n} (hu : Injective u)
    (v : Fin 3 → Fin 3 → ℝ) (q : Quad ℝ) (hq : (fourMat q v).det ≠ 0) :
    ∃ y : Point 3, (fourMat (fun i k =>
      (if s i.castSucc k then (-1:ℝ) else 1) * (y k - x (u i) k)^m) v).det ≠ 0 := by
  obtain ⟨t,ht,et⟩ := extend_four hn hu
  obtain ⟨j,hj⟩ := (transfers_value (generic_certificate hb (restrict_generic hx ht))).1 v q hq
  refine ⟨fun k => (z j k : ℝ),?_⟩
  unfold firstFour tests power at hj
  simp only [Function.comp_apply,et] at hj
  exact hj
end Rigidity.Star
