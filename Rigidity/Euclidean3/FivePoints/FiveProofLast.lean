module

public import Rigidity.Euclidean3.FivePoints.FiveProofFork

@[expose] public section

/-! The coplanar case. Join the spare label to two triangle labels
and both endpoints, then pin the new triangle. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

variable {D C : Finset (Fin n)} {z : Fin n} {ρ : ℝ}

namespace Fork
variable (f : Fork G p D a b z ρ)
include f

lemma select :
    ∃ C ⊆ D, C.card = 2 ∧ ∀ l : Config n 4 →ₗ[ℝ] ℝ,
      ∃ q, Motion G p q ∧ l q = 0 ∧ ∃ i ∈ C, sigma p q i b ≠ 0 := by
  obtain ⟨q,m,_,i,hi,ne⟩ := f.rich a (mem_insert_self _ _)
  obtain ⟨r,k,zero,j,hj,nz⟩ := f.rich i (mem_insert_of_mem hi)
  have ij : i ≠ j := fun e => nz (e ▸ zero)
  refine ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hj),by simp [ij],fun l => ?_⟩
  by_cases y : l r = 0
  · exact ⟨r,k,y,j,mem_insert_of_mem (mem_singleton_self _),nz⟩
  let t := l q / l r
  refine ⟨_,motion_sub k m t,by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ y,sub_self],
    i,mem_insert_self _ _,fun e => ne ?_⟩
  change edgeForm p i b (q - t • r) = 0 at e
  rw [map_sub,map_smul,show edgeForm p i b r = 0 from zero,smul_zero,sub_zero] at e
  exact e

lemma unique (sub : C ⊆ D) (sz : C.card = 2)
    (y : Point 4) (k : ∀ i ∈ insert z C, p i ⬝ᵥ y = 0)
    (e : (p b - ρ • p a) ⬝ᵥ y = 0) : y = 0 := by
  obtain ⟨x,h,t,nz⟩ := f.normal
  have ad : a ∉ C := fun m => f.ad (sub m)
  have bd : b ∉ C := fun m => f.bd (sub m)
  let l := p b ⬝ᵥ y
  have u : p a ⬝ᵥ y = l * (p a ⬝ᵥ x) := by
    have r := f.branch x h t
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at e r
    rw [t] at r
    apply mul_left_cancel₀ f.nz
    unfold l
    linear_combination (p b ⬝ᵥ y) * r - e
  have v : y = l • x := by
    apply sub_eq_zero.mp
    apply orthogonal_four f.hp
      (show 4 ≤ (insert a (insert b C)).card by simp [f.ne,ad,bd,sz])
    intro i hi
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rcases mem_insert.mp hi with rfl|hi
    · exact sub_eq_zero.mpr u
    rcases mem_insert.mp hi with rfl|hi
    · rw [t,mul_one]; exact sub_self _
    rw [k i (mem_insert_of_mem hi),h i (sub hi),mul_zero,sub_self]
  have z0 := k z (mem_insert_self _ _)
  rw [v,dotProduct_smul,smul_eq_mul] at z0
  rw [v,(mul_eq_zero.mp z0).resolve_right nz,zero_smul]

lemma graft_motion {Y : Finset (Fin n)} (out : z ∉ Y) (m : Motion G p q)
    {A : Mat4} (fit : Fits Y p q A) (h : quadratic A (p z) = 0) :
    Motion (graft G z Y) p (Function.update q z (-(Aᵀ *ᵥ p z))) := by
  refine graft_iff.mpr ⟨⟨?_,?_⟩,?_⟩
  · intro i
    by_cases e : i = z
    · rw [e,Function.update_self,polar_flip,neg_eq_zero]; exact h
    rw [Function.update_of_ne e,m.1 i]
  · intro i j e
    have iz : i ≠ z := fun h => f.free j (h ▸ e)
    have jz : j ≠ z := fun h => f.free i (h ▸ e.symm)
    rw [sigma,Function.update_of_ne iz,Function.update_of_ne jz]; exact m.2 i j e
  intro i hi
  rw [sigma,Function.update_self,Function.update_of_ne (show i ≠ z from fun e => out (e ▸ hi)),
    polar_flip,fit i hi,add_neg_cancel]

theorem impossible : False := by
  obtain ⟨C,sub,sz,select⟩ := f.select
  let Y := insert a (insert b C)
  let T := insert z C
  let H := graft G z Y
  have ad : a ∉ C := fun h => f.ad (sub h)
  have bd : b ∉ C := fun h => f.bd (sub h)
  have zd : z ∉ C := fun h => f.zd (sub h)
  have zY : z ∉ Y := by simp [Y,Ne.symm f.az,Ne.symm f.bz,zd]
  have aT : a ∉ T := by simp [T,f.az,ad]
  have bT : b ∉ T := by simp [T,f.bz,bd]
  have dc : T.card = 3 := by simp [T,zd,sz]
  have yc : Y.card = 4 := by simp [Y,f.ne,ad,bd,sz]
  have fix (i) (hi : i ∈ T) (j) (hj : j ∈ T) (ne : i ≠ j) :
      FixedPair {q | Motion H p q} p i j := by
    intro q m
    obtain ⟨k,v⟩ := graft_iff.mp m
    rcases mem_insert.mp hi with rfl|g
    · exact v _ (mem_insert_of_mem (mem_insert_of_mem ((mem_insert.mp hj).resolve_left ne.symm)))
    rcases mem_insert.mp hj with rfl|l
    · exact (add_comm _ _).trans (v _ (mem_insert_of_mem (mem_insert_of_mem g)))
    exact f.fix _ (sub g) _ (sub l) ne q k
  have rat (q) (m : Motion H p q) (pin : Pinned T q) : q b = ρ • q a := by
    obtain ⟨l,h⟩ := graft_iff.mp m
    apply sub_eq_zero.mp
    apply f.unique sub sz
    · intro i hi
      have t : sigma p q i b = ρ * sigma p q i a := by
        rcases mem_insert.mp hi with e|k
        · rw [e,h b (mem_insert_of_mem (mem_insert_self _ _)),h a (mem_insert_self _ _),mul_zero]
        exact f.rat _ l _ (sub k)
      rw [sigma,sigma,pin i hi,dotProduct_zero,dotProduct_zero,add_zero,add_zero] at t
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,t,sub_self]
    rw [identity a b ρ l,f.edge_ab l,mul_zero]
  obtain ⟨L,h⟩ := interpolation f.hp yc
  obtain ⟨q,m,x,i,hi,nz⟩ := select (second p z L)
  have mg := f.graft_motion zY m (h q) x
  obtain ⟨r,mr,pr,same⟩ := Bad.pin f.hp dc aT fix mg
  have k := forbid f.jt f.hp dc aT bT f.ne fix f.nz rat mr pr
  have t := same i b
  rw [sigma,pr _ (mem_insert_of_mem hi),rat r mr pr,k,smul_zero,dotProduct_zero,
    dotProduct_zero,add_zero,sigma,Function.update_of_ne f.bz,
    Function.update_of_ne (show i ≠ z from fun e => zd (e ▸ hi))] at t
  exact nz t.symm

end Fork
end Rigidity.E3.FiveProof
