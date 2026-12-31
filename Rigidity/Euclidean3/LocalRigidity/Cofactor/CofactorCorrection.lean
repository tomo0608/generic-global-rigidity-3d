module

public import Rigidity.Euclidean3.LocalRigidity.Cofactor.CofactorMatroid
public import Rigidity.Euclidean3.Complexity.LinearAlgebra.Cyclic

@[expose] public section

/-! A velocity on a terminal set is correctable at a terminal if replacing
the velocity there can freeze every incident pair. Record the auxiliary
velocities as a second copy of the labels at the same positions. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cofactor
variable {n : ℕ} {V S : Finset (Fin n)} {p : Config n 2} {u z : Config n 3}
  {F : Pairs n} {v i j : Fin n}

def Correct (p : Config n 2) (S : Finset (Fin n)) (u : Config n 3) (i : Fin n) : Prop :=
  ∃ x : Point 3, ∀ j ∈ S, cofactorRow (p i - p j) ⬝ᵥ (x - u j) = 0

def mark (p : Config n 2) (S : Finset (Fin n)) : Submodule ℝ (Config n 3) where
  carrier := {u | ∀ i ∈ S, Correct p S u i}
  zero_mem' := fun _ _ => ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    intro a b h k i hi
    obtain ⟨x,hx⟩ := h i hi
    obtain ⟨y,hy⟩ := k i hi
    refine ⟨x+y,fun j hj => ?_⟩
    rw [Pi.add_apply,add_sub_add_comm,dotProduct_add,hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro c a h i hi
    obtain ⟨x,hx⟩ := h i hi
    refine ⟨c • x,fun j hj => ?_⟩
    rw [Pi.smul_apply,← smul_sub,dotProduct_smul,hx j hj,smul_zero]

abbrev Double (n : ℕ) := Bool → Config n 3
abbrev Link (n : ℕ) := Bool × Fin n × Fin n

def links (F : Pairs n) (S : Finset (Fin n)) : Finset (Link n) :=
  (F.image (Prod.mk false)) ∪ ((S ×ˢ S).image (Prod.mk true))

def linkMap (E : Finset (Link n)) (p : Config n 2) : Double n →ₗ[ℝ] (E → ℝ) where
  toFun u e := cofactorRow (p e.val.2.1 - p e.val.2.2) ⬝ᵥ
    (u e.val.1 e.val.2.1 - u false e.val.2.2)
  map_add' := by
    intro u z
    funext e
    simp only [Pi.add_apply,add_sub_add_comm,dotProduct_add]
  map_smul' := by
    intro a u
    funext e
    simp only [Pi.smul_apply,← smul_sub,dotProduct_smul,RingHom.id_apply]

def forget (n : ℕ) : Double n →ₗ[ℝ] Config n 3 := LinearMap.proj false

lemma forget_range (fs : F ⊆ pairs V) (S : Finset (Fin n)) (p : Config n 2) :
    (LinearMap.ker (linkMap (links F S) p)).map (forget n) = flex p F ⊓ mark p S := by
  apply le_antisymm
  · rintro _ ⟨q,h,rfl⟩
    replace h := LinearMap.mem_ker.mp h
    refine ⟨(mem_flex fs).mpr (fun e m => ?_),fun i hi => ⟨q true i,fun j hj => ?_⟩⟩
    · exact congrFun h ⟨(false,e),mem_union_left _ (mem_image.mpr ⟨e,m,rfl⟩)⟩
    exact congrFun h ⟨(true,i,j),mem_union_right _
      (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩)⟩
  intro q h
  have ex (i : Fin n) : ∃ x : Point 3, i ∈ S →
      ∀ j ∈ S, cofactorRow (p i - p j) ⬝ᵥ (x - q j) = 0 := by
    by_cases hi : i ∈ S
    · obtain ⟨x,a⟩ := h.2 i hi
      exact ⟨x,fun _ => a⟩
    exact ⟨0,fun m => (hi m).elim⟩
  choose z hz using ex
  let u : Double n := fun b => if b then z else q
  refine ⟨u,LinearMap.mem_ker.mpr ?_,rfl⟩
  funext e
  rcases e with ⟨e,he⟩
  rcases mem_union.mp he with k|k
  · obtain ⟨a,m,rfl⟩ := mem_image.mp k
    exact (mem_flex fs).mp h.1 a m
  obtain ⟨⟨i,j⟩,m,rfl⟩ := mem_image.mp k
  exact hz i (mem_product.mp m).1 j (mem_product.mp m).2

lemma unmarked (p : Config n 2) : mark p ∅ = ⊤ := by
  exact top_unique fun _ _ i hi => (notMem_empty _ hi).elim

end Rigidity.E3.Cofactor
