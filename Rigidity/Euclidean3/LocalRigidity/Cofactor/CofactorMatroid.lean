module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorFrame
public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorTrivial

@[expose] public section

/-! The actual polynomial cofactor rank is a K₅-matroid on every
active vertex set. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3
namespace Cofactor
variable {n : ℕ} {X : Finset (Fin n)} {p : Config n 2}

def extend (X : Finset (Fin n)) : (X → Point 3) →ₗ[ℝ] Config n 3 where
  toFun u i := if h : i ∈ X then u ⟨i,h⟩ else 0
  map_add' := by intro u v; funext i; by_cases h : i ∈ X <;> simp [h]
  map_smul' := by intro u v; funext i; by_cases h : i ∈ X <;> simp [h]

lemma extend_eq {u : X → Point 3} {i} (hi : i ∈ X) : extend X u i = u ⟨i,hi⟩ := by
  simp [extend,hi]

lemma clique_upper (xn : 3 ≤ X.card) : cofactorRank (pairs X) + 6 ≤ 3 * X.card := by
  obtain ⟨p,hp⟩ := generic n
  let L := (rows (pairs X) p).comp (extend X)
  have sub : LinearMap.range (rows (pairs X) p) ≤ LinearMap.range L := by
    rintro _ ⟨u,rfl⟩
    refine ⟨fun i => u i,?_⟩
    funext e
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp e.property).1
    rw [show L = _ from rfl,LinearMap.comp_apply,rows_apply (Subset.refl _),
      rows_apply (Subset.refl _),rate,extend_eq a,extend_eq b]
    rfl
  have null : LinearMap.range (params X p) ≤ LinearMap.ker L := by
    rintro _ ⟨c,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp e.property).1
    rw [show L = _ from rfl,LinearMap.comp_apply,rows_apply (Subset.refl _),rate,extend_eq a,extend_eq b]
    exact rigid_rate p c _ _
  have low := Submodule.finrank_mono null
  rw [LinearMap.finrank_range_of_inj (params_inj hp xn)] at low
  have dim := L.finrank_range_add_finrank_ker
  simp only [Point,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe,Module.finrank_pi_fintype] at low dim
  simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at dim
  rw [rank_eq hp]
  have := Submodule.finrank_mono sub
  rw [mul_comm]
  omega

end Cofactor

open Cofactor in
theorem cofactor_matroid {n} (V : Finset (Fin n)) : K5Matroid V cofactorRank := by
  refine ⟨fun F _ => Cofactor.rank_bound F,fun _ _ => Cofactor.rank_inc,
    fun _ fs _ ds => Cofactor.rank_submod fs ds,?_⟩
  intro X xs size
  refine ⟨?_,fun _ => Cofactor.k5_independent xs size⟩
  have h := Cofactor.clique_upper (show 3 ≤ X.card by omega)
  have cnt := pairs_twice X
  rw [size] at cnt h
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (pairs X).card by omega)
  have lo := Cofactor.rank_inc (erase_subset e (pairs X)) (pairs_mono xs)
  rw [Cofactor.k5_independent xs size (erase_ssubset he),card_erase_of_mem he] at lo
  omega

end Rigidity.E3
