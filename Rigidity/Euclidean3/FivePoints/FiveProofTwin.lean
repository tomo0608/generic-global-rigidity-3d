module

public import Rigidity.Euclidean3.FivePoints.FiveProofSpan

@[expose] public section

/-! Two degree-six neighbours of one degree-five vertex. Both
restriction maps retain the motion on their common labels. -/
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


lemma K_of_J (d : Six G V S p u v a M) (m : q ∈ W G (V.erase u) p u a M) : q ∈ d.K := by
  have mr : Motion (restrict G (V.erase u)) p q := m.1
  have op := opposite d.k.hp d.hx.four.ge (d.hx.fit q) (i := v)
    (fun i hi => mr.2 v i ⟨nbr_subset d.s.hw,mem_filter.mp (mem_erase.mp hi).2⟩)
  have z := mr.2 v d.b ⟨nbr_subset d.s.hw,mem_filter.mp d.hx.mem⟩
  have t := mr.1 v
  rw [sigma,op,polar_flip] at z
  rw [op,polar_flip,neg_eq_zero] at t
  refine ⟨⟨restrict_motion mr v,m.2⟩,Prod.ext ?_ t⟩
  change p v ⬝ᵥ (q d.b - d.X q *ᵥ p d.b) = 0
  rwa [dotProduct_sub,sub_eq_add_neg]

lemma update_K (d : Six G V S p u v a M) (jt : Source.jt44) (m : q ∈ d.K) :
    Function.update q v (d.L q *ᵥ p v) ∈ W G (V.erase u) p u a M := by
  refine ⟨d.extend jt m,?_⟩
  change first p u a M (Function.update q v (d.L q *ᵥ p v)) = 0
  rw [d.k.test_same (r := q) u (fun i hi =>
    Function.update_of_ne (fun e : i = v => d.out (e ▸ hi)) _ _)]
  exact m.1.2

lemma alpha_J (d : Six G V S p u v a M) (jt : Source.jt44)
    (m : q ∈ W G (V.erase u) p u a M) (z : d.alpha q = 0) :
    TrivialOn (V.erase u) p q := by
  have k := d.K_of_J m
  obtain ⟨_,A,sk,f⟩ := (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans d.big)).mp
    (d.alpha_kernel jt k z)
  refine ⟨A,sk,fun i hi => ?_⟩
  by_cases e : i = v
  · subst i
    have mr : Motion (restrict G (V.erase u)) p q := m.1
    have op := opposite d.k.hp d.hx.four.ge (show Fits ((B₁).erase d.b) p q A from
      fun j hj => f _ (nbr_subset (mem_erase.mp hj).2)) (i := v)
      (fun j hj => mr.2 v j ⟨nbr_subset d.s.hw,mem_filter.mp (mem_erase.mp hj).2⟩)
    rw [op,sk,neg_mulVec,neg_neg]
  exact f i (mem_erase.mpr ⟨e,hi⟩)

lemma edge_value (d : Six G V S p u v a M) (hi : i ∈ Y₁) (q : Config n 4) (j : Fin n) :
    sigma p q i j = p i ⬝ᵥ d.beta j q := by
  change sigma p q i j = p i ⬝ᵥ (q j + (d.L q)ᵀ *ᵥ p j)
  rw [sigma,d.s.fit q i hi,dotProduct_add,mulVec_transpose,dotProduct_comm (p i) (p j ᵥ* d.L q),
    ← dotProduct_mulVec]

structure Twin (d : Six G V S p u v a M) (e : Six G V S p u w a M) : Prop where
  jt : Source.jt44
  ne : v ≠ w

namespace Twin
variable (c : Twin d e)
include c

lemma leaves : w ∈ Y₁ := mem_erase.mpr ⟨c.ne.symm,e.s.hw⟩
lemma size : (Δ).card = 3 := by rw [card_erase_of_mem c.leaves,d.s.four]
lemma outside : w ∉ B₁ := disjoint_left.mp (d.disjoint c.jt) e.s.hw
lemma dis : Disjoint Δ B₁ :=
  Disjoint.mono (Subset.trans (erase_subset _ _) (erase_subset _ _)) (Subset.refl _) (d.disjoint c.jt)
lemma oldB (hi : i ∈ B₁) : i ∈ J₀ :=
  mem_erase.mpr ⟨fun g => c.outside (g ▸ hi),nbr_subset hi⟩

lemma alpha_same (q : Config n 4) (x : Point 4) :
    d.alpha (Function.update q w x) = d.alpha q :=
  d.hx.same (fun i hi => Function.update_of_ne (fun g : i = w => c.outside (g ▸ hi)) _ _)

lemma inject (m : q ∈ e.K) (z : ∀ i ∈ Δ, p i ⬝ᵥ d.alpha q = 0) :
    q ∈ cliqueSpace J₂ p := by
  let r := Function.update q w (e.L q *ᵥ p w)
  have mr : r ∈ W G (V.erase u) p u a M := e.update_K c.jt m
  have x := d.alpha_zero (d.K_of_J mr)
  have h : d.alpha r = 0 := by
    have n : v ∉ Δ := fun k => notMem_erase _ _ (mem_erase.mp k).2
    apply orthogonal_four d.k.hp
      (show 4 ≤ (insert v Δ).card by rw [card_insert_of_notMem n,c.size])
    intro i hi
    rcases mem_insert.mp hi with g|g
    · rw [g]; exact x
    rw [show d.alpha r = d.alpha q from c.alpha_same _ _]
    exact z i g
  obtain ⟨K,sk,f⟩ := d.alpha_J c.jt mr h
  refine (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans e.big)).mpr ⟨vertex m.1,K,sk,?_⟩
  intro i hi
  simpa [r,(mem_erase.mp hi).1] using f i (mem_erase.mp hi).2

lemma on_K (hj : j ∈ B₁) {t : ℝ} (rat : ∀ q ∈ W₁, d.beta j q = t • d.alpha q)
    (hi : i ∈ Δ) (m : q ∈ e.K) : sigma p q i j = t * (p i ⬝ᵥ d.alpha q) := by
  let r := Function.update q w (e.L q *ᵥ p w)
  have mr := d.K_of_J (e.update_K c.jt m)
  have z := d.edge_value (mem_erase.mp hi).2 r j
  rw [rat _ mr.1,show d.alpha r = d.alpha q from c.alpha_same _ _,dotProduct_smul,
    smul_eq_mul] at z
  simpa only [sigma,r,Function.update_of_ne (mem_erase.mp hi).1,
    Function.update_of_ne (mem_erase.mp (c.oldB hj)).1] using z

end Twin
end Six
end Rigidity.E3.FiveProof
