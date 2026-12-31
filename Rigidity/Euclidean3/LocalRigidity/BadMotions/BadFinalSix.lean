module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadFreedom

@[expose] public section

/-! Exclusion of two external neighbours of degree six. The three
remaining neighbours and two active labels give the pinned obstruction. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G H : Graph n} {S V T D : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w i j c : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable (d : Six G V S p u v a ℓ M)
local notation "J₁" => Finset.erase (V.erase u) v
local notation "W₁" => W G J₁ p ℓ a M
local notation "B₁" => nbr G (V.erase u) v
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "C₁" => cliqueSpace J₁ p
include d
variable (e : Six G V S p u w a ℓ M)
local notation "J₂" => Finset.erase (V.erase u) w
local notation "B₂" => nbr G (V.erase u) w
local notation "Y₂" => Finset.erase (nbr G V u) w
local notation "W₂" => W G J₂ p ℓ a M
local notation "D₀" => nbr G V u \ insert v (singleton w)
local notation "T₀" => Finset.erase J₁ w
local notation "W₀" => W G T₀ p ℓ a M
include e
local notation "H₀" => sealGraph G S D₀

omit d in
lemma away {j} (hj : j ∈ B₂) : j ∉ D₀ :=
  fun h => disjoint_left.mp e.disjoint (mem_sdiff.mp h).1 hj

lemma kill_pinned (ne : v ≠ w) (m : Motion (restrict H₀ T₀) p q)
    (pinD : Pinned D₀ q) (pinB : Pinned B₂ q) : TrivialOn T₀ p q := by
  obtain ⟨mq,tr⟩ := d.pass_seal e m
  let r := Function.update q w 0
  have same (i) (h : i ≠ w) : r i = q i := Function.update_of_ne h _ _
  have mr : r ∈ W₁ := by
    refine ⟨update_motion mq.1 _ (dotProduct_zero _) ?_,?_⟩
    · rw [e.layer d]
      intro i hi
      rw [pinB _ hi,dotProduct_zero,dotProduct_zero,add_zero]
    change first p ℓ a M r = 0
    rw [d.k.toAnchor.test_same (r := q) ℓ (fun i hi => same i (fun h => e.out (h ▸ hi)))]
    exact mq.2
  have t : TrivialOn S p r := by
    obtain ⟨A,sk,f⟩ := tr
    exact ⟨A,sk,fun i hi => (same i (fun h => e.out (h ▸ hi))).trans (f i hi)⟩
  have py : Pinned Y₁ r := by
    intro i hi
    by_cases iw : i = w
    · simp [r,iw]
    obtain ⟨iv,h⟩ := mem_erase.mp hi
    exact (same i iw).trans (pinD _ (mem_sdiff.mpr ⟨h,by simp [iv,iw]⟩))
  have sub : D₀ ⊆ Y₁ := fun i hi =>
    mem_erase.mpr ⟨fun k => (mem_sdiff.mp hi).2 (by simp [k]),(mem_sdiff.mp hi).1⟩
  obtain ⟨A,sk,f⟩ := d.pinned (triple d.s.degreeFive d.s.hw e.s.hw ne) sub mr t py
  exact ⟨A,sk,fun i hi => (same i (mem_erase.mp hi).1).symm.trans (f _ (mem_erase.mp hi).2)⟩

lemma kill (ne : v ≠ w) {t : Fin n → ℝ} (k : ∀ j ∈ B₂, ∀ q ∈ W₂, e.beta j q = t j • e.alpha q)
    (hj : j ∈ B₂) (nz : t j ≠ 0)
    (m : Motion (restrict H₀ T₀) p q) (z : ∀ i ∈ D₀, sigma p q i j = 0) :
    TrivialOn T₀ p q := by
  have dc : (D₀).card = 3 := triple d.s.degreeFive d.s.hw e.s.hw ne
  obtain ⟨r,mr,pr,same⟩ := pin d.k.hp dc (e.away (v := v) hj) (d.fixed_D e) m
  have mq := (d.pass_seal e m).1
  have g (i) (hi : i ∈ D₀) : p i ⬝ᵥ e.alpha q = 0 :=
    (mul_eq_zero.mp ((d.common_rate e ne hj (k j hj) mq hi).symm.trans (z _ hi))).resolve_left nz
  have b : Pinned B₂ r := by
    intro c hc
    apply orthogonal_four d.k.hp (show 4 ≤ (insert c D₀).card by rw [card_insert_of_notMem
      (e.away (v := v) hc),dc]) _
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact mr.1 _
    have f := same i c
    rw [d.common_rate e ne hc (k _ hc) mq h,g _ h,mul_zero,sigma,pr _ h,dotProduct_zero,add_zero] at f
    exact f
  have tr := d.kill_pinned e ne mr pr b
  have big := d.k.size.ge.trans (card_le_card (d.common e))
  exact trivial_of_fixed d.k.hp ((by decide : 4 ≤ 5).trans big) m.1
    (fun x hx y hy _ => (same x y).symm.trans (tr_rate tr hx hy))

theorem impossible (ne : v ≠ w) : False := by
  obtain ⟨t,k,h⟩ := e.propbeta
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp h
  obtain ⟨hi,ni⟩ := mem_filter.mp hi
  obtain ⟨hj,nj⟩ := mem_filter.mp hj
  have trap : Trap H₀ T₀ D₀ p i j (t j / t i) := by
    refine ⟨d.k.hp,triple d.s.degreeFive d.s.hw e.s.hw ne,triple_sub (w := w) (v := v),d.into' e hi,
      d.into' e hj,ij,e.away (v := v) hi,e.away (v := v) hj,div_ne_zero nj ni,d.fixed_D e,?_,
      fun _ m => d.kill e ne k hj nj m,d.freedom e ne⟩
    intro q m c hc
    have mq := (d.pass_seal e m).1
    rw [d.common_rate e ne hj (k _ hj) mq hc,d.common_rate e ne hi (k _ hi) mq hc,
      ← mul_assoc,div_mul_cancel₀ _ ni]
  have sz := d.three_less e ne
  exact trap.impossible d.s.toMinimal (notMem_erase w _) (by omega)

end Six
end Rigidity.E3.Bad
