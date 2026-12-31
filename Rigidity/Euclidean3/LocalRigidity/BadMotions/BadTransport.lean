module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadResolve

@[expose] public section

/-! Transport along the motions of the first deletion. An identity
with a variable scalar has an extra derivative term. We force that
term to vanish by working at two independent motions. -/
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

lemma on_S (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q) (mr : r ∈ W₁) :
    ∃ t : ℝ, ∀ i ∈ S, ∀ j ∈ S, sigma p r i j = t * sigma p q i j := by
  obtain ⟨i,j,x,y,h⟩ := d.directions
  obtain ⟨R,s,_,dp,_,f,k⟩ := d.modulo (d.both h).2 mr (fun _ : Unit => 0)
  let a := second p u d.L (r - s) / second p u d.L y
  have l := d.K.sub_mem k (d.K.smul_mem a h.mr)
  obtain ⟨z,mz,same⟩ := d.lift l (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h.nz,sub_self])
  obtain ⟨t,A,sk,g⟩ := d.s.unimotion d.k.hp m nt mz
  refine ⟨t,fun b hb c hc => ?_⟩
  have e := Rule.eqZero (d.diff_rate dp f (mem_erase.mp (d.subS hb)).1
    (mem_erase.mp (d.subS hc)).1) (tr_rate h.tr hb hc)
  have v : sigma p (z - t • q) b c = 0 := by
    rw [sigma,g b (d.s.sub hb),g c (d.s.sub hc)]
    exact skew_pair sk _ _
  have eq : sigma p z b c = sigma p (r - s - a • y) b c := by
    rw [sigma,same _ (d.subS hb),same _ (d.subS hc)]; rfl
  rw [rate_sub,eq,rate_sub,tr_rate h.tr hb hc,mul_zero,sub_zero,
    show sigma p (r - s) b c = sigma p r b c - sigma p s b c from
      map_sub (ratePair p b c) r s,e,sub_zero,sub_eq_zero] at v
  exact v

lemma beta_rate (hi : i ∈ Y₁) : sigma p q i j = p i ⬝ᵥ d.beta j q := by
  change sigma p q i j = p i ⬝ᵥ (q j + (d.L q)ᵀ *ᵥ p j)
  rw [sigma,d.s.fit q i hi,dotProduct_add,mulVec_transpose,
    dotProduct_comm (p i) (p j ᵥ* d.L q),← dotProduct_mulVec]

variable (e : Six G V S p u w a ℓ M)
local notation "B₂" => nbr G (V.erase u) w
local notation "Y₂" => Finset.erase (nbr G V u) w
local notation "W₂" => W G (Finset.erase (V.erase u) w) p ℓ a M
local notation "D₀" => nbr G V u \ insert v (singleton w)
include e

lemma avoid : v ∉ B₂ := fun h => disjoint_left.mp e.disjoint d.s.hw h

lemma other_K (m : q ∈ d.K) :
    ∃ y ∈ e.K, e.alpha y = e.alpha q ∧ ∀ i, i ≠ v → y i = q i := by
  let y := Function.update q v (d.L q *ᵥ p v)
  have same (i) (ne : i ≠ v) : y i = q i := Function.update_of_ne ne _ _
  refine ⟨y,e.from_U (d.extend m) ?_,e.hx.same (fun i hi =>
    same i (fun h => d.avoid e (h ▸ hi))),same⟩
  rw [d.k.toAnchor.test_same (r := q) ℓ (fun i hi => same i (fun h => d.out (h ▸ hi)))]
  exact m.1.2

lemma other_zero (_ne : v ≠ w) (m : q ∈ d.K) (z : ∀ i ∈ D₀, p i ⬝ᵥ e.alpha q = 0)
    (hi : i ∈ S) (hj : j ∈ S) : sigma p q i j = 0 := by
  obtain ⟨y,my,ey,same⟩ := d.other_K e m
  have a : e.alpha y = 0 := by
    apply orthogonal_four d.k.hp d.s.four.ge _
    intro b hb
    by_cases bw : b = w
    · subst b; exact e.alpha_zero my
    obtain ⟨bv,hb⟩ := mem_erase.mp hb
    rw [ey]; exact z b (mem_sdiff.mpr ⟨hb,by simp [bv,bw]⟩)
  have h := e.vanish (e.alpha_kernel my a) (e.subS hi) (e.subS hj)
  rw [sigma,same i (mem_erase.mp (d.subS hi)).1,same j (mem_erase.mp (d.subS hj)).1] at h
  exact h

lemma other_rate {t : ℝ} (hj : j ∈ B₂) (k : ∀ q ∈ W₂, e.beta j q = t • e.alpha q)
    (m : q ∈ d.K) (hi : i ∈ D₀) : sigma p q i j = t * (p i ⬝ᵥ e.alpha q) := by
  obtain ⟨y,my,ey,same⟩ := d.other_K e m
  obtain ⟨h,n⟩ := mem_sdiff.mp hi
  simp only [mem_insert,mem_singleton,not_or] at n
  have b : sigma p q i j = sigma p y i j := by
    rw [sigma,sigma,same i n.1,same j (fun h => d.avoid e (h ▸ hj))]
  rw [b,e.beta_rate (mem_erase.mpr ⟨n.2,h⟩),k y my.1,ey,dotProduct_smul,smul_eq_mul]

lemma rate_delta {t : ℝ} (hj : j ∈ B₂) (k : ∀ q ∈ W₂, e.beta j q = t • e.alpha q)
    (h : d.Transverse q) (m : r ∈ W₁) :
    ∃ a : ℝ, ∀ i ∈ D₀, sigma p r i j - t * (p i ⬝ᵥ e.alpha r) = a * (p i ⬝ᵥ e.alpha q) := by
  let y : Unit ⊕ (Fin 4 × Fin 4) → ℝ := Sum.elim (fun _ => t) (fun z => e.X q z.1 z.2)
  obtain ⟨R,s,z,dp,dy,c,ms⟩ := d.modulo h m y
  let A : Mat4 := .of fun b c => z (.inr (b,c))
  have dt : R.relate t (z (.inl ())) := dy (.inl ())
  have dx : R.mat (e.X q) A := fun b c => dy (.inr (b,c))
  have da : R.vec (e.alpha q) (e.alpha s) := (e.hx.derivative (d.avoid e) dp c.rate dx).2
  refine ⟨z (.inl ()),fun i hi => ?_⟩
  have iv : i ≠ v := fun h => (mem_sdiff.mp hi).2 (by simp [h])
  have jv : j ≠ v := fun h => d.avoid e (h ▸ hj)
  have f := d.diff_rate dp c iv jv
  rw [d.other_rate e hj k h.1 hi] at f
  have u := R.unique f (R.mul dt (Rule.dot (dp i iv) da))
  rw [zero_dotProduct,add_zero] at u
  have l := d.other_rate e hj k ms hi
  rw [show sigma p (r - s) i j = sigma p r i j - sigma p s i j from
    map_sub (ratePair p i j) r s,map_sub,dotProduct_sub] at l
  exact show _ = z (.inl ()) * _ by linear_combination l + u

lemma transport (ne : v ≠ w) {t : ℝ} (hj : j ∈ B₂) (k : ∀ q ∈ W₂, e.beta j q = t • e.alpha q)
    (m : r ∈ W₁) (hc : c ∈ D₀) : sigma p r c j = t * (p c ⬝ᵥ e.alpha r) := by
  obtain ⟨i,l,x,y,h⟩ := d.directions
  obtain ⟨hx,hy⟩ := d.both h
  obtain ⟨a,fa⟩ := d.rate_delta e hj k hx m
  obtain ⟨b,fb⟩ := d.rate_delta e hj k hy m
  have z := d.other_zero e ne (d.K.sub_mem (d.K.smul_mem a h.m) (d.K.smul_mem b h.mr))
    (fun i hi => by
      rw [map_sub,map_smul,map_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,
        smul_eq_mul,← fa i hi,← fb i hi,sub_self]) h.hi h.hj
  change ratePair p i l _ = 0 at z
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at z
  change a * sigma p x i l - b * sigma p y i l = 0 at z
  rw [tr_rate h.tr h.hi h.hj,mul_zero,sub_zero] at z
  exact sub_eq_zero.mp ((fa _ hc).trans (by rw [(mul_eq_zero.mp z).resolve_right h.act,zero_mul]))

end Six
end Rigidity.E3.Bad
