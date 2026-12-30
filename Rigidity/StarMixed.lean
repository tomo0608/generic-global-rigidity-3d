import Rigidity.StarPad
open Function
noncomputable section
namespace Rigidity.Star

lemma align {I : Type} {n : ℕ} (hn : 5 ≤ n) (e : I ↪ Fin 5) (b : I ↪ Fin n) :
    ∃ t : Fin 5 ↪ Fin n, ∀ i, t (e i) = b i := by
  classical
  letI := Fintype.ofInjective e e.injective
  let f := Fin.castLEEmb hn
  let a := e.trans f
  let E := a.toEquivRange.symm.trans b.toEquivRange
  refine ⟨f.trans E.extendSubtype.toEmbedding,?_⟩
  intro i
  change E.extendSubtype (a i) = b i
  rw [E.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  change (b.toEquivRange (a.toEquivRange.symm (a.toEquivRange i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {V W J : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {L : V →ₗ[ℝ] W} {D : V →ₗ[ℝ] (J → Point 3)} {g : J → Point 3}

/-- Ordinary edges have distinct centers. Auxiliary edges carry unconstrained
directions and their true endpoints are encoded by D. -/
theorem mixed_joint {n m : ℕ} (hn : 5 ≤ n) (lo : 2 ≤ m) (hi : m ≤ 15)
    [Fintype J] (hj : Fintype.card J ≤ 5) (ordinary : J → Prop)
    (b : J → Fin n) (hb : Set.InjOn b {j | ordinary j})
    (hc : ∀ w : Point 3, ∃ v, L v = 0 ∧ ∀ j, D v j = w)
    (h : Joint L D g) {x : Config n 3} (hx : AlgebraicGeneric x) :
    Dense {y : Point 3 | ∀ s : J → Fin 3 → Bool, ∃ q : J → Point 3,
      Joint L D q ∧ ∀ j, ordinary j → ∀ k,
        q j k = (if s j k then (-1:ℝ) else 1) * (y k - x (b j) k)^m} := by
  classical
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := J) (β := Fin 5) (by simpa using hj)
  let f : Subtype ordinary ↪ Fin 5 := ⟨fun j => e j.val,
    fun _ _ he => Subtype.ext (e.injective he)⟩
  let u : Subtype ordinary ↪ Fin n := ⟨fun j => b j.val,
    fun i j he => Subtype.ext (hb i.property j.property he)⟩
  obtain ⟨t,ht⟩ := align hn f u
  refine Dense.mono ?_ (replace_padded lo hi e hc h (restrict_generic hx t.injective))
  intro y hy s
  let S : Pattern := extend e s (fun _ _ => false)
  refine ⟨_,hy S,?_⟩
  intro j hj k
  have eq : t (e j) = b j := ht ⟨j,hj⟩
  simp only [comp_apply,power,S,e.injective.extend_apply,eq]
end Rigidity.Star
