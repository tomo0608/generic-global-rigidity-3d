module

public import Rigidity.Euclidean3.Stress.Stress

@[expose] public section

/-! Shared kernels in the graph-level version of GHT §4. The four affine
coordinates are supplemented by one free coordinate per inactive label. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n} {x : Fin n → ℝ}

theorem full_span (hp : AlgebraicGeneric p) (size : 4 ≤ V.card) : FullSpan V p := by
  intro u c h
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq
    (show 3 ≤ (V.erase o).card by rw [card_erase_of_mem ho]; omega)
  let e := (equivFinOfCardEq card).symm
  let f : Fin 3 → Fin n := fun i => (e i).val
  have hm (k) : f k ≠ o ∧ f k ∈ V := mem_erase.mp (sub (e k).property)
  apply mulVec_injective_of_isUnit
    (frame_unit hp o f (fun _ _ h => e.injective (Subtype.ext h)) (fun i => (hm i).1))
  rw [mulVec_zero]
  funext i
  change (p (f i) - p o) ⬝ᵥ u = 0
  rw [sub_dotProduct,h _ (hm i).2,h _ ho,sub_self]

abbrev AffParams (V : Finset (Fin n)) := ℝ × Point 3 × (↥(Vᶜ) → ℝ)

def affineMap (V : Finset (Fin n)) (p : Config n 3) : AffParams V →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := if hi : i ∈ V then z.1 + p i ⬝ᵥ z.2.1 else z.2.2 ⟨i,mem_compl.mpr hi⟩
  map_add' := by
    intro a b
    funext i
    by_cases hi : i ∈ V <;> simp [hi,dotProduct_add]; ring
  map_smul' := by
    intro t a
    funext i
    by_cases hi : i ∈ V <;> simp [hi,dotProduct_smul,mul_add]

lemma affine_inj (hp : AlgebraicGeneric p) (size : 4 ≤ V.card) :
    Function.Injective (affineMap V p) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨c,u,w⟩ h
  have val (i) (hi : i ∈ V) : c + p i ⬝ᵥ u = 0 := by
    simpa [affineMap,hi] using congrFun h i
  have uz := full_span hp size u (-c) (fun i hi => by linarith [val i hi])
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
  have cz : c = 0 := by simpa [uz] using val i hi
  have wz : w = 0 := by
    funext a
    simpa [affineMap,mem_compl.mp a.property] using congrFun h a.val
  rw [cz,uz,wz]
  rfl

lemma affine_range : x ∈ LinearMap.range (affineMap V p) ↔ AffineValues V p x := by
  constructor
  · rintro ⟨⟨c,u,w⟩,rfl⟩
    exact ⟨c,u,fun i hi => by simp [affineMap,hi]⟩
  rintro ⟨c,u,h⟩
  refine ⟨⟨c,u,fun i => x i⟩,?_⟩
  funext i
  by_cases hi : i ∈ V
  · simp [affineMap,hi,h i hi]
  simp [affineMap,hi]

theorem AffineValues.shared (hx : AffineValues V p x) : SharedKernel G V p x := by
  obtain ⟨c,u,h⟩ := hx
  intro M s
  funext i
  have a : ∑ j, M i j = 0 := by simpa [mulVec,dotProduct] using congrFun s.constant i
  have b (k) : ∑ j, M i j * p j k = 0 := congrFun (s.coordinate k) i
  change ∑ j, M i j * x j = 0
  have eq (j) : M i j * x j = M i j * c + ∑ k, (M i j * p j k) * u k := by
    by_cases z : M i j = 0
    · simp [z]
    rw [h j (s.support i j z).2.1,mul_add,dotProduct,mul_sum]
    simp only [mul_assoc]
  simp_rw [eq,sum_add_distrib]
  rw [← sum_mul,a,zero_mul,zero_add,sum_comm]
  simp_rw [← sum_mul,b,zero_mul,sum_const_zero]

theorem Stress.kernel_eq (s : Stress G V p M) (hp : AlgebraicGeneric p) (size : 4 ≤ V.card)
    (r : M.rank = V.card - 4) :
    LinearMap.ker M.mulVecLin = LinearMap.range (affineMap V p) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    exact LinearMap.mem_ker.mpr ((affine_range.mp hx).shared M s)
  rw [LinearMap.finrank_range_of_inj (affine_inj hp size)]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,r,Module.finrank_pi,Fintype.card_fin] at h
  have le := card_le_univ V
  rw [Fintype.card_fin] at le
  simp only [AffParams,Point,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
    Fintype.card_fin,Fintype.card_coe,card_compl]
  omega

theorem MaxStress.shared_iff (maximal : MaxStress G V p) (hp : AlgebraicGeneric p)
    (size : 4 ≤ V.card) : SharedKernel G V p x ↔ AffineValues V p x := by
  refine ⟨fun sh => ?_,AffineValues.shared⟩
  obtain ⟨M,s,r⟩ := maximal
  rw [← affine_range,← s.kernel_eq hp size r]
  exact LinearMap.mem_ker.mpr (sh M s)

/-- This is the remaining direction of GHT 4.4 after using the rank criterion. -/
def SharedSufficiency : Prop :=
  ∀ {n} (G : Graph n) (V : Finset (Fin n)), 5 ≤ V.card → ∀ p, AlgebraicGeneric p →
    (∀ x, SharedKernel G V p x → AffineValues V p x) → GGR G V

theorem ght44_of_rank (rankCrit : Source.ghtRank) (suff : SharedSufficiency) : Source.ght44 := by
  intro n G V size p hp
  exact ⟨fun hg _ => (((rankCrit G V size p hp).mp hg).shared_iff hp (by omega)).mp,
    suff G V size p hp⟩

end Rigidity.E3
