module

public import Rigidity.FourFiber

@[expose] public section

noncomputable section
open Function Finset Matrix
open scoped Classical
namespace Rigidity.Four
variable {d n m : ℕ}

abbrev Doubled (d : ℕ) := Fin d ⊕ Fin d

def pairRow (m : ℕ) (a b c t : Point d) : Doubled d → ℝ :=
  Sum.elim (fun k => a k * t k ^ m - c k) (fun k => b k * (t k - 1)^m + c k)

lemma shifts {r s : ℝ} (hm : 2 ≤ m)
    (h : ∀ t : ℝ, t^m*r + ((t-1)^m - (-1)^m)*s = 0) : r = 0 ∧ s = 0 := by
  have mp : m ≠ 0 := by omega
  have h1 := h 1
  have h2 := h 2
  norm_num [zero_pow mp] at h1 h2
  have ge : (2:ℝ)^2 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  have hs : s = 0 := by
    rcases Nat.even_or_odd m with he|ho
    · rw [he.neg_one_pow] at h1 h2
      apply (mul_eq_zero.mp (show (2:ℝ)^m * s = 0 by
        have e : r = s := by linarith
        rw [← e]
        linarith)).resolve_left
      positivity
    · rw [ho.neg_one_pow] at h1 h2
      have eq : r = -s := by linarith
      rw [eq] at h2
      exact (mul_eq_zero.mp (show ((2:ℝ)^m - 2)*s = 0 by linarith)).resolve_left (by linarith)
  exact ⟨by simpa [hs] using h1,hs⟩

lemma row_total (hm : 2 ≤ m) {a b : Point d} (c : Point d)
    (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (L : (Doubled d → ℝ) →ₗ[ℝ] ℝ) (h : ∀ t, L (pairRow m a b c t) = 0) :
    ∀ r, L r = 0 := by
  have mp : m ≠ 0 := by omega
  let E (j : Doubled d) : Doubled d → ℝ := Pi.single j (1:ℝ)
  have both (k : Fin d) : L (E (.inl k)) = 0 ∧ L (E (.inr k)) = 0 := by
    have hh (s : ℝ) : pairRow m a b c (Pi.single k s) - pairRow m a b c 0 =
        (s^m * a k) • E (.inl k) + (((s-1)^m - (-1)^m)* b k) • E (.inr k) := by
      funext i
      cases i with
      | inl i | inr i =>
        by_cases he : i = k <;> simp [pairRow,E,Pi.single_apply,he,zero_pow mp]
        ring
    have ht (s : ℝ) := congrArg L (hh s)
    simp only [map_sub,h,sub_self,map_add,map_smul,smul_eq_mul,mul_assoc] at ht
    obtain ⟨r,t⟩ := shifts (r := a k * L (E (.inl k))) (s := b k * L (E (.inr k)))
      hm (fun s => (ht s).symm)
    exact ⟨(mul_eq_zero.mp r).resolve_left (ha k),(mul_eq_zero.mp t).resolve_left (hb k)⟩
  have zero (i : Doubled d) : L (E i) = 0 := by
    cases i with
    | inl k => exact (both k).1
    | inr k => exact (both k).2
  intro r
  have e : r = ∑ i, r i • E i := by
    funext i
    simp [Finset.sum_apply,E,Pi.single_apply,mul_ite]
  rw [e,map_sum]
  simp [zero]

lemma select_rows {ι T : Type} [Fintype ι] [DecidableEq ι] (R : ι → T → ι → ℝ)
    (h : ∀ i (L : (ι → ℝ) →ₗ[ℝ] ℝ), (∀ t, L (R i t) = 0) → ∀ r, L r = 0) :
    ∃ t : ι → T, (Matrix.of (fun i => R i (t i))).det ≠ 0 := by
  have aux (S : Finset ι) : ∃ A : Matrix ι ι ℝ, A.det ≠ 0 ∧ ∀ i ∈ S, ∃ t, A i = R i t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨A,ha,hs⟩ := ih
      let L := (Matrix.detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap.toLinearMap A i
      have ex : ∃ t, L (R i t) ≠ 0 := by
        by_contra! bad
        have z := h i L bad (A i)
        change (A.updateRow i (A i)).det = 0 at z
        rw [Matrix.updateRow_eq_self] at z
        exact ha z
      obtain ⟨t,ht⟩ := ex
      refine ⟨A.updateRow i (R i t),ht,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨t,Matrix.updateRow_self ..⟩
      · rw [Matrix.updateRow_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hs _ hj
  obtain ⟨A,ha,hs⟩ := aux univ
  choose t ht using fun i => hs i (mem_univ _)
  have e : A = Matrix.of (fun i => R i (t i)) := by ext i j; exact congrFun (ht i) j
  exact ⟨t,by rwa [← e]⟩


theorem simultaneous_pair (hm : 2 ≤ m) (hn : n = 2*d) (a b : Config n d) (c : Point d)
    (ha : ∀ i k, a i k ≠ 0) (hb : ∀ i k, b i k ≠ 0) :
    ∃ x : Config n d, AlgebraicGeneric x ∧ ∀ v w : Point d,
      (∀ i, (∑ k, (a i k * x i k ^ m - c k) * v k) +
        ∑ k, (b i k * (x i k-1)^m + c k) * w k = 0) → v = 0 ∧ w = 0 := by
  let e : Doubled d ≃ Fin n := Fintype.equivOfCardEq (by simp [Doubled,hn,two_mul])
  let R := fun j t => pairRow m (a (e j)) (b (e j)) c t
  let M := fun x : Config n d => Matrix.of fun j => R j (x (e j))
  have cont : Continuous (fun x => (M x).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases j <;> simp only [M,Matrix.of_apply,R,pairRow,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  obtain ⟨t,ht⟩ := select_rows R (fun i => row_total hm c (ha (e i)) (hb (e i)))
  let U := {x | (M x).det ≠ 0}
  have ne : U.Nonempty := by
    refine ⟨t ∘ e.symm,?_⟩
    have eq : M (t ∘ e.symm) = Matrix.of (fun i => R i (t i)) := by
      ext i j
      simp only [M,Matrix.of_apply,Function.comp_apply,Equiv.symm_apply_apply]
    change (M (t ∘ e.symm)).det ≠ 0
    rw [eq]
    exact ht
  obtain ⟨x,hx,hnz⟩ := (dense_algebraic n d).exists_mem_open
    (show IsOpen U from isOpen_ne_fun cont continuous_const) ne
  refine ⟨x,hx,?_⟩
  intro v w he
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((M x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hnz))
  have ze : (Sum.elim v w : Doubled d → ℝ) = 0 := by
    apply inj
    rw [mulVec_zero]
    funext j
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,M,Matrix.of_apply,R,
      pairRow,Sum.elim_inl,Sum.elim_inr]
    exact he (e j)
  exact ⟨funext fun k => congrFun ze (.inl k),funext fun k => congrFun ze (.inr k)⟩

abbrev Pattern (n d : ℕ) := Fin n → Fin n → Fin d → Bool

def epsilon (b : Bool) : ℝ := if b then -1 else 1
lemma eps_ne (b : Bool) : epsilon b ≠ 0 := by cases b <;> simp [epsilon]

def clique (m : ℕ) (s : Pattern n d) (x : Config n d) : Prop :=
  ∀ u : Config n d, (∀ i j : Fin n, i < j →
    ∑ k, epsilon (s i j k) * (x j k - x i k)^m * (u i k - u j k) = 0) →
    ∀ i j, u i = u j

def toSigns (s : Pattern n d) (i : Slot (⊤ : Graph n) d) :=
  s (src i.1) (dst i.1) i.2

theorem clique_iff (m : ℕ) (s : Pattern n d) (x : Config n d) :
    clique m s x ↔ Rigid (signedPower m (toSigns s) x) := by
  have eq (u : Config n d) (e : Edge (⊤ : Graph n)) :
      ∑ k, epsilon (s (src e) (dst e) k) * (x (dst e) k - x (src e) k)^m *
        (u (src e) k - u (dst e) k) =
        (-1:ℝ)^m * rate (signedPower m (toSigns s) x) u e := by
    rw [rate,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [signedPower,toSigns,epsilon,diff]
    rw [show x (dst e) k - x (src e) k = -1 * (x (src e) k - x (dst e) k) by ring,mul_pow]
    exact mul_assoc _ _ _ |>.trans (by ac_rfl)
  constructor
  · intro h u hu
    apply h u
    intro i j lt
    let e : Edge (⊤ : Graph n) := ⟨(i,j),lt,lt.ne⟩
    exact (eq u e).trans (by rw [hu,mul_zero])
  · intro h u hu
    apply h u
    intro e
    have z := eq u e
    rw [hu (src e) (dst e) e.property.1] at z
    exact (mul_eq_zero.mp z.symm).resolve_left (by simp)

theorem clique_transfer (m : ℕ) (s : Pattern n d)
    {x y : Config n d} (hx : AlgebraicGeneric x) (hy : clique m s y) : clique m s x := by
  rcases n with _|n
  · intro _ _ i; exact Fin.elim0 i
  rw [clique_iff,← eval_pinPolynomial 0,eval_ne hx]
  intro h
  exact (eval_pinPolynomial 0 m (toSigns s) y).mpr ((clique_iff _ _ _).mp hy)
    (by rw [h,map_zero])

end Rigidity.Four
