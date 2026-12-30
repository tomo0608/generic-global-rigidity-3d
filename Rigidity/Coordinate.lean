import Rigidity.Critical
open scoped Classical
open MvPolynomial Function
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {x : Config n d}

lemma TwoConnected.off_constant {α : Type} (h : TwoConnected G) (c : Fin n) (f : Fin n → α)
    (he : ∀ i j, i ≠ c → j ≠ c → G.Adj i j → f i = f j)
    {a b : Fin n} (ha : a ≠ c) (hb : b ≠ c) : f a = f b := by
  by_contra bad
  let S := {i | i ≠ c ∧ f i = f a}
  obtain ⟨i,hi,j,hj,jc,adj⟩ := h.2 c S (fun e => e.1 rfl) a ⟨ha,rfl⟩ b
    (fun e => bad e.2.symm) hb
  exact hj ⟨jc,(he i j hi.1 jc adj).symm.trans hi.2⟩

lemma TwoConnected.is_constant {α : Type} (h : TwoConnected G) (f : Fin n → α)
    (he : ∀ i j, G.Adj i j → f i = f j) (a b : Fin n) : f a = f b := by
  have hn := h.1
  have ex : ∃ c : Fin n, a ≠ c ∧ b ≠ c := by
    by_contra! no
    have a0 := no ⟨0,by omega⟩
    have a1 := no ⟨1,by omega⟩
    have a2 := no ⟨2,by omega⟩
    simp [Ne,Fin.ext_iff] at a0 a1 a2
    omega
  obtain ⟨c,ha,hb⟩ := ex
  exact h.off_constant c f (fun i j _ _ => he i j) ha hb

lemma coordinate_functional (hx : AlgebraicGeneric x) (k : Fin d) (a : Fin n) :
    ∃ L : ℝ →ₗ[ℚ] ℝ, ∀ i, L (x i k) = if i = a then 1 else 0 := by
  let A := (aeval (flat x) : MvPolynomial (Fin n × Fin d) ℚ →ₐ[ℚ] ℝ).toLinearMap
  have inj : Injective A := hx
  obtain ⟨B,hB⟩ := LinearMap.exists_leftInverse_of_injective A (LinearMap.ker_eq_bot.mpr inj)
  let v := fun j : Fin n × Fin d => if j.1 = a then (1:ℝ) else 0
  let C := (aeval v : MvPolynomial (Fin n × Fin d) ℚ →ₐ[ℚ] ℝ).toLinearMap
  refine ⟨C.comp B,fun i => ?_⟩
  have e : A (X (i,k)) = x i k := aeval_X _ _
  rw [← e,LinearMap.comp_apply,show B (A (X (i,k))) = X (i,k) from LinearMap.congr_fun hB _]
  exact aeval_X v (i,k)

theorem coordinate_unique (h : TwoConnected G) (hx : AlgebraicGeneric x)
    (k : Fin d) (u : Fin n → ℝ)
    (len : ∀ i j, G.Adj i j → |u i - u j| = |x i k - x j k|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ t : ℝ, ∀ i, u i = s * x i k + t := by
  choose L hL using coordinate_functional hx k
  have off (c : Fin n) {a b : Fin n} (ha : a ≠ c) (hb : b ≠ c) :
      L c (u a) = L c (u b) := by
    apply h.off_constant c (fun i => L c (u i)) _ ha hb
    intro i j hi hj adj
    apply sub_eq_zero.mp
    rw [← map_sub]
    rcases abs_eq_abs.mp (len i j adj) with e|e <;> simp [e,map_sub,hL,hi,hj]
  have hn := h.1
  have ex (i : Fin n) : ∃ j, j ≠ i := by
    by_cases z : i.val = 0
    · exact ⟨⟨1,by omega⟩,by simp [Ne,Fin.ext_iff,z]⟩
    · exact ⟨⟨0,by omega⟩,by simp [Ne,Fin.ext_iff,Ne.symm z]⟩
  choose j hj using ex
  let s := fun i => L i (u i) - L i (u (j i))
  have edge (a b : Fin n) (adj : G.Adj a b) :
      s a = s b ∧ (s a = 1 ∨ s a = -1) ∧ u a - u b = s a * (x a k - x b k) := by
    have ea : s a = L a (u a - u b) := by
      unfold s; rw [map_sub,off a (hj a) adj.ne.symm]
    have eb : s b = -(L b (u a - u b)) := by
      unfold s; rw [map_sub,off b (hj b) adj.ne,neg_sub]
    rcases abs_eq_abs.mp (len a b adj) with e|e <;>
      simp [ea,eb,e,map_sub,hL,adj.ne,adj.ne.symm]
  let o : Fin n := ⟨0,by omega⟩
  have const := h.is_constant s (fun a b ha => (edge a b ha).1)
  have edge_exists : ∃ a b, G.Adj a b := by
    obtain ⟨i,_,j,_,_,adj⟩ := h.2 ⟨2,by omega⟩ {o} (by simp [o]) o rfl ⟨1,by omega⟩ (by simp [o]) (by simp)
    exact ⟨i,j,adj⟩
  obtain ⟨a,b,ab⟩ := edge_exists
  refine ⟨s a,(edge a b ab).2.1,u o - s a * x o k,?_⟩
  intro i
  have q := h.is_constant (fun v => u v - s a * x v k) (by
    intro v w vw
    have e := (edge v w vw).2.2
    rw [const v a,mul_sub] at e
    dsimp; linarith) i o
  linarith

theorem congruent_of_coordinate_lengths (h : TwoConnected G) (hx : AlgebraicGeneric x)
    (p : ℝ) {y : Config n d} (σ : Equiv.Perm (Fin d))
    (len : ∀ k i j, G.Adj i j → |y i k - y j k| = |x i (σ k) - x j (σ k)|) :
    Congruent p x y := by
  choose s hs using fun k => coordinate_unique h hx (σ k) (fun i => y i k) (len k)
  choose t ht using fun k => (hs k).2
  have sq (k) : s k * s k = 1 := by rcases (hs k).1 with e|e <;> simp [e]
  let T : Point d ≃ Point d := {
    toFun := fun z k => s k * z (σ k) + t k
    invFun := fun z k => s (σ.symm k) * (z (σ.symm k) - t (σ.symm k))
    left_inv := by
      intro z
      funext k
      simp [← mul_assoc,sq]
    right_inv := by
      intro z
      funext k
      simp [← mul_assoc,sq] }
  refine ⟨T,?_,fun i => funext fun k => (ht k i).symm⟩
  intro a b
  unfold measureP
  rw [← Equiv.sum_comp σ (fun k => |a k - b k| ^ p)]
  apply Finset.sum_congr rfl
  intro k _
  change |s k * a (σ k) + t k - (s k * b (σ k) + t k)| ^ p = _
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  rcases (hs k).1 with e|e <;> simp [e]

theorem global_of_coordinate_lengths {p : ℝ} (h : TwoConnected G) (hx : PGeneric p x)
    (recover : ∀ y, Equivalent G p x y → ∃ σ : Equiv.Perm (Fin d),
      ∀ k i j, G.Adj i j → |y i k - y j k| = |x i (σ k) - x j (σ k)|) :
    Global G p x := by
  intro y hy
  obtain ⟨σ,he⟩ := recover y hy
  exact congruent_of_coordinate_lengths h (Four.algebraic_of_pGeneric hx) p σ he
end Rigidity
