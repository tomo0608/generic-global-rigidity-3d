module

public import Rigidity.Euclidean3.Covers.Paste

@[expose] public section

/-! Count the independent affine restrictions by codimension. Inactive
labels contribute equally to both dimensions and cancel. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
variable {n : ℕ} {G : Graph n} {V X Y : Finset (Fin n)} {L : Blocks n}
  {p : Config n 3} {x : Fin n → ℝ}

def piecewiseSpace (L : Blocks n) (p : Config n 3) : Submodule ℝ (Fin n → ℝ) :=
  ⨅ X ∈ L, LinearMap.range (affineMap X p)

lemma piecewise_mem : x ∈ piecewiseSpace L p ↔ ∀ X ∈ L, AffineValues X p x := by
  simp only [piecewiseSpace,Submodule.mem_iInf,affine_range]

lemma piecewise_cons : piecewiseSpace (X :: L) p =
    LinearMap.range (affineMap X p) ⊓ piecewiseSpace L p := by
  ext x
  simp only [Submodule.mem_inf,piecewise_mem,affine_range,List.mem_cons]
  exact ⟨fun h => ⟨h _ (.inl rfl),fun Y hy => h Y (.inr hy)⟩,by
    rintro ⟨a,b⟩ Y (rfl|k)
    · exact a
    exact b Y k⟩

lemma affine_dim (hp : AlgebraicGeneric p) (sz : 4 ≤ X.card) :
    Module.finrank ℝ (LinearMap.range (affineMap X p)) + X.card = n + 4 := by
  rw [LinearMap.finrank_range_of_inj (affine_inj hp sz)]
  have le := card_le_univ X
  rw [Fintype.card_fin] at le
  simp only [AffParams,Point,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
    Fintype.card_fin,Fintype.card_coe,card_compl]
  omega

def excess (X : Finset (Fin n)) : ℤ := (X.card : ℤ) - 4

lemma piecewise_dim (hp : AlgebraicGeneric p) (size : ∀ X ∈ L, 4 ≤ X.card) :
    (n : ℤ) ≤ Module.finrank ℝ (piecewiseSpace L p) + (L.map excess).sum := by
  induction L with
  | nil =>
    have e : piecewiseSpace [] p = ⊤ := by ext; simp [piecewise_mem]
    rw [e,finrank_top]
    simp
  | cons X L ih =>
    have d := affine_dim hp (size X (by simp))
    have b := ih (fun Y hy => size Y (by simp [hy]))
    let S := LinearMap.range (affineMap X p)
    let T := piecewiseSpace L p
    have k := Submodule.finrank_sup_add_finrank_inf_eq S T
    have l := Submodule.finrank_le (S ⊔ T)
    rw [Module.finrank_pi,Fintype.card_fin] at l
    rw [piecewise_cons,List.map_cons,List.sum_cons,excess]
    change (n : ℤ) ≤ Module.finrank ℝ (S ⊓ T : Submodule ℝ (Fin n → ℝ)) + _
    change Module.finrank ℝ S + _ = _ at d
    change (n : ℤ) ≤ Module.finrank ℝ T + _ at b
    omega

lemma capacity_sum (L : Blocks n) :
    (L.map capacity).sum = 3 * (L.map excess).sum + 6 * L.length := by
  induction L with
  | nil => simp
  | cons X L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,capacity,excess,Nat.cast_add,
      Nat.cast_one]
    ring

theorem hinge_lower (hp : AlgebraicGeneric p) (size : 4 ≤ V.card)
    (big : ∀ X ∈ L, 4 ≤ X.card)
    (glue : ∀ x, (∀ X ∈ L, AffineValues X p x) → AffineValues V p x) :
    capacity V + 6 * ((L.length : ℤ) - 1) ≤ (L.map capacity).sum := by
  have sub : piecewiseSpace L p ≤ LinearMap.range (affineMap V p) :=
    fun _ h => affine_range.mpr (glue _ (piecewise_mem.mp h))
  have d := Submodule.finrank_mono sub
  have t := piecewise_dim hp big
  have a := affine_dim hp size
  rw [capacity_sum,capacity]
  omega

end Rigidity.E3
