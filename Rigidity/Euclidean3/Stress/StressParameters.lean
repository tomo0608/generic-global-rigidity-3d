module

public import Rigidity.FiniteExtrema
public import Rigidity.Euclidean3.Stress.CGT
public import Rigidity.Euclidean3.FivePoints.FiveProofJets

@[expose] public section

/-! Use free entries of the stress as independent parameters alongside
the vertex coordinates. Differentiation may prescribe both sets. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p : Config n 3} {M : StressMatrix n}

lemma coordinates {ι : Type} [Fintype ι] (T : Submodule ℝ (ι → ℝ))
    (base : Finset ι) (hit : ∀ y : ι → ℝ, ∃ x ∈ T, ∀ i ∈ base, x i = y i) :
    ∃ S : Finset ι, base ⊆ S ∧ (∀ y : ι → ℝ, ∃ x ∈ T, ∀ i ∈ S, x i = y i) ∧
      ∀ x ∈ T, (∀ i ∈ S, x i = 0) → x = 0 := by
  let good := {S : Finset ι | base ⊆ S ∧ ∀ y : ι → ℝ, ∃ x ∈ T, ∀ i ∈ S, x i = y i}
  obtain ⟨S,⟨bs,sur⟩,max⟩ := Rigidity.maximal_in good (Set.toFinite good)
    ⟨base,Subset.refl _,hit⟩
  refine ⟨S,bs,sur,fun x hx z => ?_⟩
  funext j
  by_contra ne
  have e : S = insert j S := by
    apply max _ _ (subset_insert j S)
    refine ⟨Subset.trans bs (subset_insert _ _),fun y => ?_⟩
    obtain ⟨w,hw,eq⟩ := sur y
    refine ⟨w + ((y j - w j) / x j) • x,T.add_mem hw (T.smul_mem _ hx),fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|h
    · rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ ne]
      ring
    simp [z i h,eq i h]
  exact ne (z j (by rw [e]; simp))

abbrev Entries (n : ℕ) := Fin n × Fin n
def entries (M : StressMatrix n) (e : Entries n) := M e.1 e.2

def Parameterized (G : Graph n) (V : Finset (Fin n)) (p : Config n 3)
    (M : StressMatrix n) : Prop :=
  AlgebraicGeneric p ∧ Stress G V p M ∧ ∃ S : Finset (Entries n),
    AlgebraicIndependent ℚ (Sum.elim (flat p) (fun i : S => entries M i.val)) ∧
    ∀ N, Stress G V p N → (∀ i ∈ S, entries N i = 0) → N = 0

theorem exists_parameters (G : Graph n) (V : Finset (Fin n)) :
    ∃ p M, Parameterized G V p M := by
  let I := (Fin n × Fin 3) ⊕ Entries n
  let f : I → Fin (Fintype.card I) × Fin 1 := fun i => (Fintype.equivFin I i,0)
  obtain ⟨q,hq⟩ := (Four.dense_algebraic (Fintype.card I) 1).nonempty
  let z := flat q ∘ f
  have hz : AlgebraicIndependent ℚ z := (show AlgebraicGeneric q from hq).comp f
    (fun _ _ h => (Fintype.equivFin I).injective (congrArg Prod.fst h))
  let p : Config n 3 := fun i j => z (.inl (i,j))
  let T := LinearMap.ker ((stressSystem G V).map (Four.evaluate p)).mulVecLin
  obtain ⟨S,_,sur,inj⟩ := coordinates T ∅ (fun _ => ⟨0,T.zero_mem,by simp⟩)
  obtain ⟨x,m,h⟩ := sur (fun i => z (.inr i))
  refine ⟨p,asMatrix x,hz.comp Sum.inl Sum.inl_injective,(stress_system_iff x).mp m,S,?_,?_⟩
  · let g : ((Fin n × Fin 3) ⊕ S) → I := Sum.map id Subtype.val
    have a : Sum.elim (flat p) (fun i : S => entries (asMatrix x) i.val) = z ∘ g := by
      funext i
      cases i with
      | inl _ => rfl
      | inr i => exact h _ i.property
    rw [a]
    exact hz.comp g (Function.injective_id.sumMap Subtype.val_injective)
  intro N s k
  have b := inj (entries N) ((stress_system_iff _).mpr s) k
  exact Matrix.ext fun i j => congrFun b (i,j)

end Rigidity.E3.GHT
