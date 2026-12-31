module

public import Rigidity.Euclidean3.Geometry.Deform

@[expose] public section

/-! Vary the scalar product, inserting one vector at a time.
The previous non-neighbours give a full-row-rank system at zero. -/
noncomputable section
open Finset Matrix Polynomial
open scoped Classical
namespace Rigidity.E3.Gale
variable {n : ℕ} {κ : Type} [Fintype κ] {G : Graph n} {V S : Finset (Fin n)}
  {M : StressMatrix n} {p : Config n 3}

lemma gram_symm {R : Type} [CommRing R] {J : Matrix κ κ R} (s : J.IsSymm)
    (Z : Matrix (Fin n) κ R) : (Z * J * Zᵀ).IsSymm := by
  show (Z * J * Zᵀ)ᵀ = _
  rw [transpose_mul,transpose_mul,transpose_transpose,s.eq,Matrix.mul_assoc]

lemma extend_rows (s : Stress G V p M) (hp : AlgebraicGeneric p)
    (r : M.rank = V.card - 4) (degree : ∀ i ∈ V, 4 ≤ (nbr G V i).card)
    {B : Matrix (Fin n) κ ℝ} {J : Matrix κ κ P} (js : J.IsSymm)
    (fact : B * J.map (ev 0) * Bᵀ = M) (sub : S ⊆ V) :
    ∃ Z : Matrix (Fin n) κ P, (∀ i ∈ S, ev 0 ∘ Z i = B i) ∧
      (∀ i ∉ S, Z i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ G.Adj i j → (Z * J * Zᵀ) i j = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun _ _ => rfl,by simp⟩
  | @insert i S out ih =>
    have ss := Subset.trans (subset_insert i S) sub
    have iv := sub (mem_insert_self i S)
    obtain ⟨Z,hz,blank,orth⟩ := ih ss
    let U := S.filter fun j => ¬ G.Adj i j
    have us : U ⊆ S := filter_subset _ _
    have big : 4 ≤ (V \ U).card := by
      apply (degree i iv).trans
      apply card_le_card
      intro j h
      obtain ⟨v,a⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨v,fun m => (mem_filter.mp m).2 a⟩
    let f : U → Fin n := Subtype.val
    let A := (Z * J).submatrix f id
    have eq : A.map (ev 0) = (B * J.map (ev 0)).submatrix f id := by
      ext j k
      change (Z * J).map (ev 0) (f j) k = _
      rw [Matrix.map_mul]
      change (Z.map (ev 0) * J.map (ev 0)) (f j) k = (B * J.map (ev 0)) (f j) k
      rw [Matrix.mul_apply,Matrix.mul_apply]
      exact sum_congr rfl fun l _ => congrArg (· * J.map (ev 0) l k)
        (congrFun (hz _ (us j.property)) l)
    have sur : ∃ R : Matrix κ U ℝ, A.map (ev 0) * R = 1 := by
      rw [eq]
      exact row_inverse s hp r (Subset.trans us ss) big fact
    have init : A.map (ev 0) *ᵥ B i = 0 := by
      rw [eq]
      funext j
      change (B * J.map (ev 0) * Bᵀ) (f j) i = 0
      rw [fact]
      apply Classical.byContradiction
      intro nz
      have a := (s.support _ _ nz).2.2
      rcases a with t|a
      · exact out (t ▸ us j.property)
      exact (mem_filter.mp j.property).2 a.symm
    obtain ⟨y,hy,zero⟩ := lift_vector A (B i) sur init
    let T : Matrix (Fin n) κ P := .of fun j => if j = i then y else Z j
    have ti : T i = y := by funext l; simp [T]
    have ts (j) (h : j ∈ S) : T j = Z j := by
      funext l; simp [T,show j ≠ i from fun e => out (e ▸ h)]
    have col (j) (h : j ∈ S) (na : ¬ G.Adj i j) : (T * J * Tᵀ) j i = 0 := by
      change (T * J) j ⬝ᵥ T i = 0
      rw [ti]
      have row : (T * J) j = (Z * J) j := by
        funext k
        simp only [Matrix.mul_apply,ts _ h]
      rw [row]
      exact congrFun zero ⟨j,mem_filter.mpr ⟨h,na⟩⟩
    refine ⟨T,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rwa [ti]
      rw [ts _ h,hz _ h]
    · intro j hj
      simp only [mem_insert,not_or] at hj
      funext l; simp [T,hj.1,blank _ hj.2]
    intro j hj k hk ne na
    rcases mem_insert.mp hj with rfl|a
    · rw [(gram_symm js T).apply k j]
      exact col k ((mem_insert.mp hk).resolve_left ne.symm) na
    rcases mem_insert.mp hk with rfl|b
    · exact col j a (fun e => na e.symm)
    change (T * J) j ⬝ᵥ T k = 0
    have row : (T * J) j = (Z * J) j := by
      funext l
      simp only [Matrix.mul_apply,ts _ a]
    rw [row,ts _ b]
    exact orth j a k b ne na

end Rigidity.E3.Gale
