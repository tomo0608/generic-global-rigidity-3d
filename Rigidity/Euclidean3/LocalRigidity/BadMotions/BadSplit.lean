module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTransport

@[expose] public section

/-! Splitting across the two deleted neighbours, and passing the
common identities down to the smaller vertex set. -/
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

def tests := (first p v d.b d.X).prod (second p v d.X)

lemma tests_full : (W₁).map d.tests = ⊤ := by
  have h := map_null W₁ d.tests
  change finrank ℝ ((W₁).map d.tests) + finrank ℝ d.K = _ at h
  rw [d.dimK,d.dimW] at h
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [finrank_top,finrank_prod,finrank_self]
  omega

variable (e : Six G V S p u w a ℓ M)
local notation "J₂" => Finset.erase (V.erase u) w
local notation "B₂" => nbr G (V.erase u) w
local notation "Y₂" => Finset.erase (nbr G V u) w
local notation "W₂" => W G J₂ p ℓ a M
local notation "D₀" => nbr G V u \ insert v (singleton w)
local notation "T₀" => Finset.erase J₁ w
local notation "W₀" => W G T₀ p ℓ a M
include e

lemma common : S ⊆ T₀ := fun _ h => mem_erase.mpr ⟨fun k => e.out (k ▸ h),d.subS h⟩

lemma into : B₁ ⊆ T₀ := fun _ h => mem_erase.mpr ⟨fun k => e.avoid d (k ▸ h),nbr_subset h⟩

lemma into' : B₂ ⊆ T₀ := by rw [erase_right_comm]; exact e.into d

lemma layer : nbr G J₂ v = B₁ := by
  ext i
  refine ⟨fun h => mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_erase.mpr ⟨fun k => e.avoid d (k ▸ h),(mem_filter.mp h).1⟩,
      (mem_filter.mp h).2⟩⟩

lemma lift_back (m : q ∈ W₀) (z : d.tests q = 0) :
    ∃ y ∈ W₂, ∀ i, i ≠ v → y i = q i := by
  let x := -((d.X q)ᵀ *ᵥ p v)
  have mr : Motion (restrict G ((J₂).erase v)) p q := by rw [erase_right_comm]; exact m.1
  have hz : (first p v d.b d.X q,second p v d.X q) = 0 := z
  refine ⟨Function.update q v x,⟨update_motion mr _ ?_ ?_,?_⟩,fun i hi => Function.update_of_ne hi _ _⟩
  · unfold x; rw [polar_flip,neg_eq_zero]; exact congrArg Prod.snd hz
  · rw [d.layer e]
    intro i hi
    unfold x
    rw [polar_flip]
    by_cases h : i = d.b
    · subst i
      have k : p v ⬝ᵥ (q d.b - d.X q *ᵥ p d.b) = 0 := congrArg Prod.fst hz
      rw [dotProduct_sub] at k
      linarith
    rw [d.hx.fit q i (mem_erase.mpr ⟨h,hi⟩),neg_add_cancel]
  change first p ℓ a M _ = 0
  rw [d.k.toAnchor.test_same (r := q) ℓ (fun i hi => Function.update_of_ne
    (fun h : i = v => d.out (h ▸ hi)) _ _)]
  exact m.2

lemma split (m : q ∈ W₀) : ∃ x ∈ W₁, ∃ y ∈ W₂, ∀ i, i ≠ v → y i = (q - x) i := by
  obtain ⟨x,mx,h⟩ := (show d.tests q ∈ (W₁).map d.tests by rw [d.tests_full]; trivial)
  have k : x ∈ W₀ := ⟨restrict_motion (show Motion (restrict G J₁) p x from mx.1) w,mx.2⟩
  exact ⟨x,mx,d.lift_back e (Submodule.sub_mem _ m k) (by rw [map_sub,h,sub_self])⟩

lemma one_cut (m : q ∈ W₀) (mr : Motion (restrict G V) p r) (hi : i ∈ S) (hj : j ∈ S)
    (act : sigma p r i j ≠ 0) (z : sigma p q i j = 0) : TrivialOn S p q := by
  have nt : ¬ TrivialOn S p r := fun tr => act (tr_rate tr hi hj)
  obtain ⟨x,mx,y,my,same⟩ := d.split e m
  obtain ⟨s,k⟩ := d.on_S mr nt mx
  obtain ⟨t,l⟩ := e.on_S mr nt my
  have f (b) (hb : b ∈ S) (c) (hc : c ∈ S) :
      sigma p q b c = (s + t) * sigma p r b c := by
    have u := l b hb c hc
    have h : sigma p y b c = sigma p (q - x) b c := by
      rw [sigma,same b (mem_erase.mp (d.subS hb)).1,same c (mem_erase.mp (d.subS hc)).1]
      rfl
    rw [h,show sigma p (q - x) b c = sigma p q b c - sigma p x b c from
      map_sub (ratePair p b c) q x,k b hb c hc] at u
    linear_combination u
  have st := (mul_eq_zero.mp ((f _ hi _ hj).symm.trans z)).resolve_right act
  exact trivial_of_fixed d.k.hp (by rw [d.k.size]; decide)
    (show Motion (restrict G T₀) p q from m.1).1 (fun b hb c hc _ =>
      (f _ hb _ hc).trans (by rw [st,zero_mul]))

lemma common_rate (ne : v ≠ w) {t : ℝ} (hj : j ∈ B₂)
    (k : ∀ q ∈ W₂, e.beta j q = t • e.alpha q)
    (m : q ∈ W₀) (hi : i ∈ D₀) : sigma p q i j = t * (p i ⬝ᵥ e.alpha q) := by
  obtain ⟨x,mx,y,my,same⟩ := d.split e m
  have iv : i ≠ v := fun h => (mem_sdiff.mp hi).2 (by simp [h])
  have jv : j ≠ v := fun h => d.avoid e (h ▸ hj)
  have iw : i ≠ w := fun h => (mem_sdiff.mp hi).2 (by simp [h])
  have a : e.alpha y = e.alpha (q - x) := e.hx.same (fun b hb => same b (fun h => d.avoid e (h ▸ hb)))
  have b : sigma p y i j = sigma p (q - x) i j := by rw [sigma,same i iv,same j jv]; rfl
  have f := e.beta_rate (q := y) (j := j) (mem_erase.mpr ⟨iw,(mem_sdiff.mp hi).1⟩)
  rw [b,show sigma p (q - x) i j = sigma p q i j - sigma p x i j from
    map_sub (ratePair p i j) q x,d.transport e ne hj k mx hi,k _ my,a,map_sub,
    dotProduct_smul,smul_eq_mul,dotProduct_sub] at f
  linear_combination f

end Six
end Rigidity.E3.Bad
