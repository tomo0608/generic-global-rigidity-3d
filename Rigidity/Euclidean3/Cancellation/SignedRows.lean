import Rigidity.Euclidean3.LocalRigidity.Circuit
import Rigidity.Euclidean3.Stress.StressNecessity
import Rigidity.Euclidean3.Stress.K55
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Signed
variable {n : ℕ} {G : Graph n} {V W U : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n} {ι : Type} [Fintype ι]


/-- One independently chosen stress per row, restricted to the non-roots. -/
def mixed (U : Finset (Fin n)) (D : ι → StressMatrix n) (f : U → ι) :
    Matrix U U ℝ := .of fun i j => D (f i) i j

def Spans (G : Graph n) (V : Finset (Fin n)) (p : Config n 3) (D : ι → StressMatrix n) :=
  (∀ i, Stress G V p (D i)) ∧
  ∀ N, Stress G V p N → ∃ c : ι → ℝ, ∀ i j, N i j = ∑ a, c a * D a i j

lemma restrict_mul {x : Fin n → ℝ} (outside : ∀ i ∉ U, x i = 0)
    (M : StressMatrix n) (i : Fin n) :
    (∑ j : U, M i j * x j) = (M *ᵥ x) i := by
  rw [← sum_subtype U (fun i => Iff.rfl) (fun j => M i j * x j)]
  exact sum_subset (subset_univ _) fun j _ hj => by simp [outside _ hj]

lemma principal (hp : AlgebraicGeneric p) (sub : W ⊆ V) (size : W.card = 4)
    (s : Stress G V p M) (r : M.rank = V.card - 4) :
    (M.submatrix (fun i : ↥(V \ W) => i.val) (fun i : ↥(V \ W) => i.val)).det ≠ 0 := by
  let U := V \ W
  let A := M.submatrix (fun i : U => i.val) (fun i : U => i.val)
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  let x : Fin n → ℝ := fun i => if h : i ∈ U then a ⟨i,h⟩ else 0
  have out (i) (h : i ∉ U) : x i = 0 := dif_neg h
  have zero (i) (hi : i ∈ U) : (M *ᵥ x) i = 0 := by
    rw [← restrict_mul out]
    have e : (fun j : U => x j.val) = a := funext fun j => dif_pos j.property
    change (A *ᵥ (fun j : U => x j.val)) ⟨i,hi⟩ = 0
    rw [e]
    exact congrFun ha ⟨i,hi⟩
  have all : M *ᵥ x = 0 := by
    obtain ⟨y,aff,agree⟩ := affine_split sub size (full_span hp size.ge) (M *ᵥ x)
    apply dotProduct_self_eq_zero.mp
    have eq : M *ᵥ x ⬝ᵥ M *ᵥ x = y ⬝ᵥ M *ᵥ x := by
      apply sum_congr rfl
      intro i _
      by_cases m : i ∈ U
      · simp [zero i m]
      have e : (M *ᵥ x) i = y i := sub_eq_zero.mp (agree i m)
      rw [e]
    rw [eq,dotProduct_mulVec,← mulVec_transpose,s.symm.eq,aff.shared M s,zero_dotProduct]
  have aff : AffineValues V p x := by
    rw [← affine_range,← s.kernel_eq hp (size.ge.trans (card_le_card sub)) r]
    exact LinearMap.mem_ker.mpr all
  have z := affine_vanish hp sub size.ge aff (fun i hi => out i (by simp [U,hi]))
  funext i
  exact (dif_pos i.property).symm.trans (z i (mem_sdiff.mp i.property).1)

lemma expansion {D : ι → StressMatrix n} (span : Spans G V p D) (s : Stress G V p M)
    (vanish : ∀ f : U → ι, (mixed U D f).det = 0) :
    (M.submatrix (fun i : U => i.val) (fun i : U => i.val)).det = 0 := by
  obtain ⟨c,h⟩ := span.2 _ s
  let T := (detRowAlternating (n := ↥U) (R := ℝ)).toMultilinearMap
  let row := fun (i : U) (a : ι) (j : U) => D a i j
  have eq : M.submatrix (fun i : U => i.val) (fun i : U => i.val) =
      (fun i : U => ∑ a, c a • row i a) := by
    ext i j
    simp [row,Finset.sum_apply,h]
  rw [eq]
  change T (fun i => ∑ a, c a • row i a) = _
  rw [T.map_sum (fun i a => c a • row i a)]
  apply sum_eq_zero
  intro f _
  rw [T.map_smul_univ (fun i => c (f i)) (fun i => row i (f i))]
  change _ • (mixed U D f).det = 0
  rw [vanish,smul_zero]


theorem cancellation_iff (hp : AlgebraicGeneric p) (big : 5 ≤ V.card)
    (sub : W ⊆ V) (size : W.card = 4) {D : ι → StressMatrix n} (span : Spans G V p D) :
    (∀ f : ↥(V \ W) → ι, (mixed (V \ W) D f).det = 0) ↔ ¬ GGR G V := by
  constructor
  · intro vanish hg
    obtain ⟨N,s,r⟩ := (ghtRank_of_cgt (cgt_of_necessity GHT.necessity) G V big p hp).mp hg
    exact principal hp sub size s r (expansion span s vanish)
  intro fail f
  obtain ⟨x,all,no⟩ := common_witness (ght44_of_cgt (cgt_of_necessity GHT.necessity)) big hp fail
  obtain ⟨y,aff,agree⟩ := affine_split sub size (full_span hp size.ge) x
  let z := fun i : ↥(V \ W) => (x-y) i.val
  have ker : mixed (V \ W) D f *ᵥ z = 0 := by
    funext i
    have s := span.1 (f i)
    have eq : D (f i) *ᵥ (x-y) = 0 := by
      rw [mulVec_sub,all _ s,aff.shared _ s,sub_zero]
    exact (restrict_mul agree (D (f i)) i.val).trans (congrFun eq i.val)
  apply by_contra
  intro ne
  have zero := Matrix.eq_zero_of_mulVec_eq_zero ne ker
  have eq : x = y := by
    apply sub_eq_zero.mp
    funext i
    by_cases m : i ∈ V \ W
    · exact congrFun zero ⟨i,m⟩
    exact agree i m
  exact no (eq.symm ▸ aff)

theorem obstruction_iff (criterion : Statement.coverCriterion)
    (hp : AlgebraicGeneric p) (big : 5 ≤ V.card) (rr : RR G V)
    (sub : W ⊆ V) (size : W.card = 4) {D : ι → StressMatrix n} (span : Spans G V p D) :
    (∀ f : ↥(V \ W) → ι, (mixed (V \ W) D f).det = 0) ↔
      K55 G V ∨ TightObstruction G V := by
  rw [cancellation_iff hp big sub size span]
  by_cases k : K55 G V
  · exact iff_of_true (k55 G V k) (.inl k)
  rw [criterion G V big k,cover_iff_no_obstruction local_cover_bound big rr,not_not,or_iff_right k]

end Rigidity.E3.Signed
