module

public import Rigidity.Euclidean3.FivePoints.FiveProofLast

@[expose] public section

/-! Two external degree-six neighbours are impossible. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

namespace Six
variable {d : Six G V S p u v a M} {e : Six G V S p u w a M}
local notation "J₁" => Finset.erase (V.erase u) v
local notation "J₂" => Finset.erase (V.erase u) w
local notation "J₀" => Finset.erase J₁ w
local notation "W₁" => W G J₁ p u a M
local notation "W₂" => W G J₂ p u a M
local notation "W₀" => W G J₀ p u a M
local notation "B₁" => nbr G (V.erase u) v
local notation "B₂" => nbr G (V.erase u) w
local notation "Y₁" => Finset.erase (nbr G V u) v
local notation "Y₂" => Finset.erase (nbr G V u) w
local notation "Δ" => Finset.erase Y₁ w

namespace Twin
variable (c : Twin d e)
include c
local notation "P₀" => aux G J₀ Δ S u

omit c in
include d in
lemma free (i) : ¬ (P₀).Adj v i := by
  have no : v ∉ J₀ := fun m => notMem_erase _ _ (mem_erase.mp m).2
  have nd : v ∉ Δ := fun m => no (subD m)
  rintro ((h|h)|h)
  · exact no h.1
  · rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_,g|g⟩
    · exact nd g.1
    exact nd g.2
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_,g|g⟩
  · exact d.s.ne g.1
  exact d.out g.2

lemma detects (t : Coeff d) (m : Motion P₀ p q) (pin : Pinned Δ q)
    (z : ∀ i ∈ Δ, sigma p q i t.j = 0) : q ∈ cliqueSpace J₀ p := by
  obtain ⟨k,h⟩ := aux_old d.k m
  have y (i) (hi : i ∈ Δ) : p i ⬝ᵥ d.alpha q = 0 := by
    have b := z i hi
    rw [c.across t.hj (t.rat _ t.hj) hi k] at b
    exact (mul_eq_zero.mp b).resolve_left t.tj
  apply c.pinned k h pin
  intro j hj
  have out : j ∉ Δ := disjoint_left.mp c.dis.symm hj
  apply orthogonal_four d.k.hp (show 4 ≤ (insert j Δ).card by rw [card_insert_of_notMem out,c.size])
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact m.1 _
  have g := c.across hj (t.rat _ hj) hi k
  rwa [sigma,pin i hi,dotProduct_zero,add_zero,y i hi,mul_zero] at g

lemma rich (t : Coeff d) (hi : i ∈ insert t.i Δ) :
    ∃ q, Motion P₀ p q ∧ sigma p q i t.j = 0 ∧ ∃ j ∈ Δ, sigma p q j t.j ≠ 0 := by
  have out : u ∉ J₀ := fun h => notMem_erase _ _ (mem_erase.mp (mem_erase.mp h).2).2
  have iv : i ∈ J₀ := insert_subset (c.oldB t.hi) subD hi
  obtain ⟨q,m,z,zero,fix,nt⟩ := c.exists_old i t.j
  obtain ⟨r,mr,h⟩ := aux_new d.k out d.s.out subD m z fix
  refine ⟨r,mr,?_,?_⟩
  · rw [sigma,h i iv,h t.j (c.oldB t.hj)]
    exact zero
  by_contra! no
  obtain ⟨s,k,ps,same⟩ := Bad.pin d.k.hp c.size (disjoint_left.mp c.dis.symm t.hi)
    aux_fixed mr
  have tr := c.detects t k ps (by intro j hj; rw [same,no _ hj])
  obtain ⟨_,A,sk,f⟩ := (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans c.oldsize)).mp tr
  apply nt
  refine ⟨(show Motion (restrict G J₀) p q from m.1).1,fun a b e => ?_⟩
  have u := same a b
  rw [sigma,sigma,f a e.1,f b e.2.1,h a e.1,h b e.2.1,skew_pair sk] at u
  exact u.symm

theorem impossible : False := by
  obtain ⟨t⟩ := d.coeff c.jt
  apply Fork.impossible (G := P₀) (p := p) (D := Δ) (a := t.i) (b := t.j)
    (z := v) (ρ := t.t t.j / t.t t.i)
  refine ⟨c.jt,d.k.hp,c.size,disjoint_left.mp c.dis.symm t.hi,disjoint_left.mp c.dis.symm t.hj,
    (fun h => notMem_erase _ _ (mem_erase.mp h).2),
    (mem_erase.mp (nbr_subset t.hi)).1,(mem_erase.mp (nbr_subset t.hj)).1,
    t.ne,div_ne_zero t.tj t.ti,free (d := d),aux_fixed,?_,fun _ hi => c.rich t hi⟩
  intro q m i hi
  have k := (aux_old d.k m).1
  rw [c.across t.hj (t.rat _ t.hj) hi k,c.across t.hi (t.rat _ t.hi) hi k,
    ← mul_assoc,div_mul_cancel₀ _ t.ti]

end Twin
end Six

theorem Minimal.six (jt : Source.jt44) (hp : AlgebraicGeneric p)
    (c : Minimal G V S p) (hu : u ∈ V) (five : Five G V S u) :
    ((nbr G V u).filter fun j => j ∉ S ∧ (nbr G V j).card = 6).card ≤ 1 := by
  by_contra! more
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp more
  obtain ⟨a,M,k⟩ := anchor_exists hp c.size
  obtain ⟨i,b,h⟩ := mem_filter.mp hv
  obtain ⟨j,l,g⟩ := mem_filter.mp hw
  obtain ⟨d⟩ := make_six k c hu five i b h
  obtain ⟨e⟩ := make_six k c hu five j l g
  exact Six.Twin.impossible (d := d) (e := e) ⟨jt,ne⟩

end Rigidity.E3.FiveProof
