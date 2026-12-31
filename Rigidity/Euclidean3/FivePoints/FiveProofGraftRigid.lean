module

public import Rigidity.Euclidean3.FivePoints.FiveProofGraft

@[expose] public section

/-! Pinning the four leaves of the auxiliary star kills the entire
motion on the remaining original vertices. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p u a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p



structure Coeff (d : Six G V S p u v a M) where
  t : Fin n → ℝ
  rat : ∀ j ∈ B₁, ∀ q ∈ W₁, d.beta j q = t j • d.alpha q
  i : Fin n
  j : Fin n
  hi : i ∈ B₁
  hj : j ∈ B₁
  ne : i ≠ j
  ti : t i ≠ 0
  tj : t j ≠ 0

lemma coeff (jt : Source.jt44) : Nonempty (Coeff d) := by
  obtain ⟨t,r,h⟩ := d.propbeta jt
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp h
  exact ⟨t,r,i,j,(mem_filter.mp hi).1,(mem_filter.mp hj).1,ne,(mem_filter.mp hi).2,
    (mem_filter.mp hj).2⟩

lemma zero_fit (k : Pinned Y₁ q) : d.L q = 0 := by
  apply fits_eq d.k.hp d.s.four.ge (d.s.fit q)
  intro i hi
  rw [k i hi,zero_mulVec]

include d in
lemma graft_trivial (jt : Source.jt44) (m : q ∈ W₁) (z : second p u M q = 0)
    (pin : Pinned Y₁ q) : q ∈ C₁ := by
  obtain ⟨t⟩ := d.coeff jt
  let H := aux G J₁ Y₁ S u
  have sub : Y₁ ⊆ J₁ := fun i hi => old i hi
  have no : u ∉ J₁ := fun h => notMem_erase _ _ (mem_erase.mp h).2
  obtain ⟨r,mr,h⟩ := aux_new d.k no d.s.out sub m z
    (fun i hi j hj _ => by rw [sigma,pin i hi,pin j hj,dotProduct_zero,dotProduct_zero,add_zero])
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Y₁).card by rw [d.s.four]; decide)
  let D := (Y₁).erase b
  have sz : D.card = 3 := by rw [show D = _ from rfl,card_erase_of_mem hb,d.s.four]
  have ds : D ⊆ Y₁ := erase_subset _ _
  have nb (i) (hi : i ∈ B₁) : i ∉ D := fun k =>
    disjoint_left.mp (d.disjoint jt) (mem_erase.mp (ds k)).2 hi
  have fix (i) (hi : i ∈ D) (j) (hj : j ∈ D) (ne : i ≠ j) :
      FixedPair {r | Motion H p r} p i j := aux_fixed i (ds hi) j (ds hj) ne
  have value (s) (ms : Motion H p s) (ps : Pinned D s) (i) (hi : i ∈ B₁) :
      s i = t.t i • d.alpha s := by
    have old := (aux_old d.k ms).1
    have b0 : s b = 0 := by
      apply orthogonal_four d.k.hp d.s.four.ge
      intro j hj
      by_cases e : j = b
      · rw [e]; exact ms.1 b
      have k := aux_fixed _ hj _ hb e _ ms
      rwa [sigma,ps j (mem_erase.mpr ⟨e,hj⟩),dotProduct_zero,add_zero] at k
    have L : d.L s = 0 := d.zero_fit (fun j hj => by
      by_cases e : j = b
      · rw [e,b0]
      exact ps j (mem_erase.mpr ⟨e,hj⟩))
    rw [← t.rat i hi _ old]
    change s i = s i + (d.L s)ᵀ *ᵥ p i
    rw [L,transpose_zero,zero_mulVec,add_zero]
  have a : Pinned D r := fun i hi => (h i (sub (ds hi))).trans (pin _ (ds hi))
  have k := forbid jt d.k.hp sz (nb _ t.hi) (nb _ t.hj) t.ne fix (div_ne_zero t.tj t.ti)
    (fun s ms ps => by
      rw [value s ms ps _ t.hi,value s ms ps _ t.hj,smul_smul,div_mul_cancel₀ _ t.ti]) mr a
  rw [value r mr a _ t.hi] at k
  have al := (smul_eq_zero.mp k).resolve_left t.ti
  have az : d.alpha q = 0 := by
    rw [← show d.alpha r = d.alpha q from d.hx.same (fun j hj => h j (nbr_subset hj)),al]
  have X0 : d.X q = 0 := by
    apply fits_eq d.k.hp d.hx.four.ge (d.hx.fit q)
    intro i hi
    have g := (mem_erase.mp hi).2
    rw [← h i (nbr_subset g),value r mr a i g,al,smul_zero,zero_mulVec]
  have e : q ∈ d.K := by
    refine ⟨m,Prod.ext ?_ ?_⟩
    · change p v ⬝ᵥ d.alpha q = 0
      rw [az,dotProduct_zero]
    change p v ⬝ᵥ d.X q *ᵥ p v = 0
    rw [X0,zero_mulVec,dotProduct_zero]
  exact d.alpha_kernel jt e az

end Six
end Rigidity.E3.FiveProof
