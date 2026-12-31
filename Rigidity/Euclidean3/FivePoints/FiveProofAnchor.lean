module

public import Rigidity.Euclidean3.FivePoints.FiveProofSeven

@[expose] public section

/-! A single scalar test for affinity on the original five labels, after
deleting an external vertex. Its position supplies the auxiliary star. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b : Fin n} {L M : Config n 4 →ₗ[ℝ] Mat4}

structure Anchor (S : Finset (Fin n)) (p : Config n 4)
    (a : Fin n) (M : Config n 4 →ₗ[ℝ] Mat4) : Prop where
  hp : AlgebraicGeneric p
  size : S.card = 5
  mem : a ∈ S
  fit : ∀ q, Fits (S.erase a) p q (M q)

lemma anchor_exists (hp : AlgebraicGeneric p) (sz : S.card = 5) :
    ∃ a M, Anchor S p a M := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨M,f⟩ := interpolation hp (show (S.erase a).card = 4 by
    rw [card_erase_of_mem ha,sz])
  exact ⟨_,_,hp,sz,ha,f⟩

namespace Anchor
open Star
variable (k : Anchor S p a M)
include k

lemma four : (S.erase a).card = 4 := by rw [card_erase_of_mem k.mem,k.size]

lemma aff_iff : AffineOn S p q ↔ residual p a M q = 0 := by
  constructor
  · rintro ⟨A,f⟩
    change q a - M q *ᵥ p a = 0
    rw [fits_eq k.hp k.four.ge (k.fit q) (show Fits _ p q A from
      fun i hi => f i (mem_erase.mp hi).2),f a k.mem,sub_self]
  intro e
  refine ⟨M q,fun i hi => ?_⟩
  by_cases h : i = a
  · subst i; exact sub_eq_zero.mp e
  exact k.fit q i (mem_erase.mpr ⟨h,hi⟩)

lemma zero (u : Fin n) (af : AffineOn S p q) : first p u a M q = 0 := by
  change p u ⬝ᵥ residual p a M q = 0
  rw [k.aff_iff.mp af,dotProduct_zero]

lemma same (eq : ∀ i ∈ S, q i = r i) : residual p a M q = residual p a M r := by
  have f : M q = M r := fits_eq k.hp k.four.ge (k.fit q)
    (fun i hi => (eq i (mem_erase.mp hi).2).trans (k.fit r i hi))
  change q a - M q *ᵥ p a = r a - M r *ᵥ p a
  rw [f,eq _ k.mem]

lemma test_same (u : Fin n) (eq : ∀ i ∈ S, q i = r i) :
    first p u a M q = first p u a M r := by
  change p u ⬝ᵥ residual p a M q = p u ⬝ᵥ residual p a M r
  rw [k.same eq]

lemma derivative {R : Rule} (out : u ∉ S) (dp : ∀ i, i ≠ u → R.vec (p i) 0)
    (d : ∀ i, i ≠ u → R.vec (q i) (r i)) {A : Mat4} (da : R.mat (M q) A) :
    M r = A ∧ R.vec (residual p a M q) (residual p a M r) := by
  have ne (i) (hi : i ∈ S) : i ≠ u := fun h => out (h ▸ hi)
  have e : M r = A := by
    apply fits_eq k.hp k.four.ge (k.fit r)
    intro i hi
    have h := ne _ (mem_erase.mp hi).2
    have z := Rule.vecEq (d i h) (Rule.mv da (dp i h)) (k.fit q i hi)
    simpa using z
  subst A
  have h := ne _ k.mem
  have t := Rule.mv da (dp a h)
  rw [mulVec_zero,zero_add] at t
  exact ⟨rfl,fun j => R.sub (d a h j) (t j)⟩

lemma nonzero (out : u ∉ S) (m : Motion (restrict G (V.erase u)) p q)
    (bad : ¬ AffineOn S p q) :
    ∃ r, Motion (restrict G (V.erase u)) p r ∧ first p u a M r ≠ 0 := by
  by_contra! no
  obtain ⟨R,dq,dA,du,dp,d,da⟩ := ruleAt k.hp u (residual p a M q) q (M q)
  let r := Function.update dq u 0
  have dr (i) (ne : i ≠ u) : R.vec (q i) (r i) := by simpa [r,ne] using d i
  have t := Rule.eqZero (Rule.dot du (k.derivative out dp dr da).2) (no q m)
  have z : p u ⬝ᵥ residual p a M r = 0 := no r (derivative_delete m dp d)
  rw [z,zero_add] at t
  exact bad (k.aff_iff.mpr (Four.dot_self_zero t))

lemma on_deleted (jt : Source.jt44) (s : Star G V S p u v L)
    (m : Motion (restrict G (V.erase u)) p q) :
    first p u a M q = 0 ↔ AffineOn S p q := by
  refine ⟨fun z => ?_,k.zero u⟩
  obtain ⟨r,mr,bad⟩ := s.deleted s.hp s.hv s.out (H := G) (fun _ m => restrict_motion m _)
  obtain ⟨t,mt,nz⟩ := k.nonzero s.out mr bad
  let c := first p u v L q / first p u v L t
  have h : first p u v L t ≠ 0 := fun g => nz (k.zero u ((s.transfer_ker jt mt).mpr g))
  have aff := (s.transfer_ker jt (motion_sub mt m c)).mpr
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self])
  have e := k.zero u aff
  rw [map_sub,map_smul,z,zero_sub,neg_eq_zero,smul_eq_mul] at e
  have zc := (mul_eq_zero.mp e).resolve_right nz
  rwa [zc,zero_smul,sub_zero] at aff

end Anchor
end Rigidity.E3.FiveProof
