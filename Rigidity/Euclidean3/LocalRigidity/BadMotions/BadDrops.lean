module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadProducts

@[expose] public section

/-! Five rank drops force a common line in the output. This
contradicts independence of the two rows at the deleted vertex. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p


namespace Frame
variable {d : Six G V S p u v a ℓ M} (f : Frame d w)
local notation "D₁" => fun i => F d w (p i)

lemma span {T : Finset (Fin n)} (sz : 4 ≤ T.card) (hp : AlgebraicGeneric p)
    {H : Submodule ℝ (ℝ × ℝ)} (h : ∀ i ∈ T, d.F w (p i) q ∈ H) (x : Point 4) :
    d.F w x q ∈ H := by
  let l : Point 4 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => d.F w x q
      map_add' := fun x y => Prod.ext (add_dotProduct x y (d.alpha q)) (add_dotProduct x y (d.beta w q))
      map_smul' := fun t x => Prod.ext (smul_dotProduct t x (d.alpha q)) (smul_dotProduct t x (d.beta w q)) }
  exact four_span hp sz l H h x

include f

lemma common (m : q ∈ W₁) (z : ∀ x, d.F w x q = 0) : q ∈ C₁ := by
  have k : q ∈ d.K := by
    rw [← d.full_ker f.hw f.full]
    exact ⟨m,z (p v)⟩
  apply d.skew_kernel k
  apply skew_of_quadratic
  intro x
  rw [f.K_row k,show x ⬝ᵥ d.alpha q = 0 from congrArg Prod.fst (z x),
    show x ⬝ᵥ d.beta w q = 0 from congrArg Prod.snd (z x),mul_zero,mul_zero,add_zero]

lemma coincide {T : Finset (Fin n)} (sz : T.card = 5)
    (low : ∀ i ∈ T, finrank ℝ ((W₁).map (d.F w (p i))) ≤ 1)
    (hi : i ∈ T) (hj : j ∈ T) :
    (W₁).map (d.F w (p i)) ≤ (W₁).map (d.F w (p j)) := by
  by_cases e : i = j
  · rw [e]
  let U := (T.erase i).erase j
  have un : U.card = 3 := by
    rw [show U = (T.erase i).erase j from rfl,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e,hj⟩),
      card_erase_of_mem hi,sz]
  have us : U ⊆ T := Subset.trans (erase_subset _ _) (erase_subset _ _)
  obtain ⟨D,ds,z,k⟩ := finite_cut W₁ (fun i => d.F w (p i)) U
  have sum : (∑ l ∈ U, finrank ℝ ((W₁).map (d.F w (p l)))) ≤ 3 :=
    le_trans (sum_le_sum (fun i hi => low i (us hi))) (by simp [un])
  have all (q) (m : q ∈ D) (a) (out : a ∉ U)
      (H : Submodule ℝ (ℝ × ℝ)) (k : d.F w (p a) q ∈ H) (x : Point 4) :
      d.F w x q ∈ H := by
    apply span (show 4 ≤ (insert a U).card by rw [card_insert_of_notMem out,un]) d.k.hp _ x
    intro l hl
    rcases mem_insert.mp hl with rfl | h
    · exact k
    rw [z q m l h]
    exact H.zero_mem
  have tiny : D ⊓ LinearMap.ker (d.F w (p i)) ≤ C₁ := by
    intro q h
    exact f.common (ds h.1) (all q h.1 i (fun t => notMem_erase _ _ (mem_erase.mp t).2) ⊥ h.2)
  have eq : D.map (d.F w (p i)) = (W₁).map (d.F w (p i)) := by
    have l := Submodule.finrank_mono tiny
    have h := map_null D (d.F w (p i))
    have u := d.dimW
    have t := low i hi
    have sub := Submodule.map_mono (f := d.F w (p i)) ds
    exact Submodule.eq_of_le_of_finrank_eq sub (le_antisymm (Submodule.finrank_mono sub) (by omega))
  rw [← eq]
  rintro _ ⟨q,h,rfl⟩
  exact all q h j (notMem_erase _ _) ((W₁).map (d.F w (p j))) ⟨q,ds h,rfl⟩ (p i)

theorem impossible : False := by
  let Y := (Y₁).filter fun i => ¬ d.Good w (p i)
  let B := (B₁).filter fun i => ¬ d.Good w (p i)
  have dis : Disjoint Y B := Disjoint.mono
    (Subset.trans (filter_subset _ _) (erase_subset _ _)) (filter_subset _ _) (d.disjoint)
  have big : 5 ≤ (Y ∪ B).card := by
    rw [card_union_of_disjoint dis]
    exact Nat.add_le_add f.lowY f.lowB
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq big
  have low (i) (hi : i ∈ T) : finrank ℝ ((W₁).map (d.F w (p i))) ≤ 1 := by
    have t : ¬ d.Good w (p i) := (mem_union.mp (sub hi)).elim
      (fun e => (mem_filter.mp e).2) (fun e => (mem_filter.mp e).2)
    have l := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
      (show (W₁).map (d.F w (p i)) ≠ ⊤ from t))
    rw [finrank_top,finrank_prod,finrank_self] at l
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card by omega)
  have inc : (W₁).map (d.F w (p v)) ≤ (W₁).map (d.F w (p j)) := by
    rintro _ ⟨q,m,rfl⟩
    exact span (by omega : 4 ≤ T.card) d.k.hp
      (fun i hi => f.coincide sz low hi hj ⟨q,m,rfl⟩) (p v)
  have t := (Submodule.finrank_mono inc).trans (low j hj)
  rw [f.full,finrank_top,finrank_prod,finrank_self] at t
  omega

end Frame
end Six
end Rigidity.E3.Bad
