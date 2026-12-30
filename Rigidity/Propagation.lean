import Rigidity.Coordinate
open Function MvPolynomial
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {x : Config n d} {p : ℝ}

lemma distinct_differences (hx : AlgebraicGeneric x) {a b : Fin n} (ne : a ≠ b) :
    Injective (fun k => |x a k - x b k|) := by
  intro i j eq
  by_contra h
  let A := (aeval (flat x) : MvPolynomial (Fin n × Fin d) ℚ →ₐ[ℚ] ℝ).toLinearMap
  have inj : Injective A := hx
  obtain ⟨B,hB⟩ := LinearMap.exists_leftInverse_of_injective A (LinearMap.ker_eq_bot.mpr inj)
  let v := fun l : Fin n × Fin d => if l = (a,i) then (1:ℝ) else 0
  let C := (aeval v : MvPolynomial (Fin n × Fin d) ℚ →ₐ[ℚ] ℝ).toLinearMap
  let L := C.comp B
  have eval (u k) : L (x u k) = v (u,k) := by
    have e : A (X (u,k)) = x u k := aeval_X _ _
    unfold L
    rw [← e,LinearMap.comp_apply,show B (A (X (u,k))) = X (u,k) from LinearMap.congr_fun hB _]
    exact aeval_X v (u,k)
  rcases abs_eq_abs.mp eq with e|e <;>
    have q := congrArg L e <;> simp [map_sub,eval,v,Ne.symm h,ne.symm] at q

def Matches (H : Graph n) (p : ℝ) (x y : Config n d) (σ : Equiv.Perm (Fin d)) :=
  ∀ k i j, H.Adj i j → |y i k - y j k|^p = |x i (σ k) - x j (σ k)|^p

theorem propagate {ι : Type} [Nonempty ι] (C : ι → Graph n)
    (cover : ∀ i j, G.Adj i j → ∃ c, (C c).Adj i j)
    (links : ∀ a b, Relation.ReflTransGen
      (fun c e => ∃ i j, (C c).Adj i j ∧ (C e).Adj i j) a b)
    (hp : 1 < p) (hx : PGeneric p x) (two : TwoConnected G)
    (localMatch : ∀ y, Equivalent G p x y → ∀ c, ∃ σ, Matches (C c) p x y σ) :
    Global G p x := by
  apply global_of_coordinate_lengths two hx
  intro y equiv
  choose σ hσ using localMatch y equiv
  have hz : p ≠ 0 := by linarith
  let a : ι := Classical.arbitrary _
  have agree (b : ι) : σ a = σ b := by
    induction links a b with
    | refl => rfl
    | @tail c e _ link ih =>
      obtain ⟨i,j,hc,he⟩ := link
      apply ih.trans
      apply Equiv.ext
      intro k
      have eq := (hσ c k i j hc).symm.trans (hσ e k i j he)
      exact distinct_differences (Four.algebraic_of_pGeneric hx) hc.ne
        ((Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) hz).mp eq)
  refine ⟨σ a,?_⟩
  intro k i j hij
  obtain ⟨c,hc⟩ := cover i j hij
  rw [agree c]
  exact (Real.rpow_left_inj (abs_nonneg _) (abs_nonneg _) hz).mp (hσ c k i j hc)
end Rigidity
