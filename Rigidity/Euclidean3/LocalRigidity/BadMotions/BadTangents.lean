module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadBeta
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTrapFinish

@[expose] public section

/-! The two directions in K. One comes from the original graph, and
one fixes the distinguished five-set. -/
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

lemma subS : S ⊆ J₁ := fun _ h =>
  mem_erase.mpr ⟨fun e => d.out (e ▸ h),d.s.oldS h⟩

lemma from_U (m : Motion (restrict G (V.erase u)) p q)
    (z : first p ℓ a M q = 0) : q ∈ d.K := by
  have op := opposite d.k.hp d.hx.four.ge (d.hx.fit q) (i := v)
    (fun i hi => m.2 v i ⟨nbr_subset d.s.hw,mem_filter.mp (mem_erase.mp hi).2⟩)
  have h := m.2 v d.b ⟨nbr_subset d.s.hw,mem_filter.mp d.hx.mem⟩
  have t := m.1 v
  rw [sigma,op,polar_flip] at h
  rw [op,polar_flip,neg_eq_zero] at t
  refine ⟨⟨restrict_motion m v,z⟩,Prod.ext ?_ t⟩
  change p v ⬝ᵥ (q d.b - d.X q *ᵥ p d.b) = 0
  rwa [dotProduct_sub,sub_eq_add_neg]

lemma in_K (m : q ∈ W₁) (h : p v ⬝ᵥ d.alpha q = 0) (t : second p v d.L q = 0) :
    q ∈ d.K := by
  let r := Function.update q v (d.L q *ᵥ p v)
  have mr : Motion (restrict G (V.erase u)) p r := by
    apply update_motion m.1 _ t
    intro i hi
    obtain ⟨a,k⟩ := d.proportional hi
    have z : p v ⬝ᵥ d.beta i q = 0 := by rw [k q m,dotProduct_smul,h,smul_zero]
    change p v ⬝ᵥ (q i + (d.L q)ᵀ *ᵥ p i) = 0 at z
    rw [dotProduct_add,mulVec_transpose,dotProduct_comm (p v) (p i ᵥ* d.L q),
      ← dotProduct_mulVec] at z
    rwa [add_comm]
  have z : first p ℓ a M r = 0 := by
    rw [d.k.toAnchor.test_same (r := q) ℓ (fun i hi => Function.update_of_ne
      (fun e : i = v => d.out (e ▸ hi)) _ _)]
    exact m.2
  have f : d.X r = d.X q := fits_eq d.k.hp d.hx.four.ge (d.hx.fit r)
    (fun i hi => (Function.update_of_ne (mem_erase.mp (nbr_subset (mem_erase.mp hi).2)).1 _ _).trans
      (d.hx.fit q i hi))
  have t' : second p v d.X r = 0 :=
    congrArg Prod.snd (show (first p v d.b d.X r, second p v d.X r) = 0 from (d.from_U mr z).2)
  change p v ⬝ᵥ d.X r *ᵥ p v = 0 at t'
  rw [f] at t'
  exact ⟨m,Prod.ext h t'⟩

lemma from_free (m : Motion (restrict G (V.erase u)) p q) (t : TrivialOn S p q) :
    q ∈ d.K := by
  obtain ⟨A,_,f⟩ := t
  exact d.from_U m (d.k.toAnchor.zero ℓ ⟨A,f⟩)

lemma vanish (m : q ∈ C₁) (hi : i ∈ J₁) (hj : j ∈ J₁) : sigma p q i j = 0 := by
  obtain ⟨_,K,sk,f⟩ := (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans d.big)).mp m
  rw [sigma,f i hi,f j hj]
  exact skew_pair sk _ _

lemma vanish_both (m : Motion (restrict G V) p q) (nt : ¬ TrivialOn S p q)
    (hi : i ∈ S) (hj : j ∈ S) (act : sigma p q i j ≠ 0)
    (mr : r ∈ d.K) (h : second p u d.L r = 0) (z : sigma p r i j = 0) : r ∈ C₁ := by
  obtain ⟨y,my,g⟩ := d.lift mr h
  obtain ⟨t,A,sk,f⟩ := d.s.unimotion d.k.hp m nt my
  have e : sigma p (y - t • q) i j = 0 := by
    rw [sigma,f i (d.s.sub hi),f j (d.s.sub hj)]
    exact skew_pair sk _ _
  have l : sigma p y i j = 0 := by rw [sigma,g _ (d.subS hi),g _ (d.subS hj)]; exact z
  rw [rate_sub,l,zero_sub,neg_eq_zero] at e
  rw [(mul_eq_zero.mp e).resolve_right act,zero_smul,sub_zero] at f
  exact (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans d.big)).mpr
    ⟨vertex mr.1,A,sk,fun k hk => (g _ hk).symm.trans (f k (mem_erase.mp (mem_erase.mp hk).2).2)⟩

omit d in
lemma tr_rate (tr : TrivialOn S p q) (hi : i ∈ S) (hj : j ∈ S) : sigma p q i j = 0 := by
  obtain ⟨A,sk,f⟩ := tr
  rw [sigma,f i hi,f j hj]
  exact skew_pair sk _ _

omit d in
def Live (G : Graph n) (V : Finset (Fin n)) (p q : Config n 4) (u v : Fin n) : Prop :=
  ∀ i ∈ (nbr G V u).erase v, ∀ j ∈ (nbr G V u).erase v, i ≠ j → sigma p q i j ≠ 0

omit d in
structure Directions (d : Six G V S p u v a ℓ M) (i j : Fin n) (q r : Config n 4) : Prop where
  hi : i ∈ S
  hj : j ∈ S
  m : q ∈ d.K
  act : sigma p q i j ≠ 0
  fix : second p u d.L q = 0
  mr : r ∈ d.K
  tr : TrivialOn S p r
  nz : second p u d.L r ≠ 0
  live : Live G V p q u v
  live' : Live G V p r u v
  kill : ∀ y ∈ d.K, second p u d.L y = 0 → sigma p y i j = 0 → y ∈ C₁

lemma directions : ∃ i j q r, d.Directions i j q r := by
  obtain ⟨q,m,nt⟩ := d.s.toCounter.nontrivial d.s.hp
  obtain ⟨i,hi,j,hj,ne,act⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ sigma p q i j ≠ 0 := by
    by_contra! h
    exact nt (trivial_of_fixed d.k.hp (by rw [d.s.size]; decide) m.1 h)
  have kill := fun y => d.vanish_both (r := y) m nt hi hj act
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (Y₁).card by rw [d.s.four]; decide)
  obtain ⟨r,mr,tr,a⟩ := d.s.free_pair d.best ⟨v,d.s.hw,d.out⟩ (mem_erase.mp hx).2 (mem_erase.mp hy).2 xy
  have kr := d.from_free mr tr
  have nz : second p u d.L r ≠ 0 := fun e => a
    (d.vanish (kill _ kr e (tr_rate tr hi hj)) (old _ hx) (old _ hy))
  refine ⟨i,j,q,r,hi,hj,d.K_of_motion m,act,(d.s.zero_tests m).2,kr,tr,nz,?_,?_,kill⟩
  · intro k hk l hl ne
    exact d.s.active_pair d.best ⟨v,d.s.hw,d.out⟩ m nt (mem_erase.mp hk).2 (mem_erase.mp hl).2 ne
  intro k hk l hl ne z
  obtain ⟨s,ms,ts,b⟩ := d.s.free_pair d.best ⟨v,d.s.hw,d.out⟩ (mem_erase.mp hk).2 (mem_erase.mp hl).2 ne
  let t := second p u d.L s / second p u d.L r
  have h := kill _ (d.K.sub_mem (d.from_free ms ts) (d.K.smul_mem t kr))
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
    (by rw [rate_sub,tr_rate ts hi hj,tr_rate tr hi hj,mul_zero,sub_zero])
  have e := d.vanish h (old _ hk) (old _ hl)
  rw [rate_sub,z,mul_zero,sub_zero] at e
  exact b e

end Six
end Rigidity.E3.Bad
