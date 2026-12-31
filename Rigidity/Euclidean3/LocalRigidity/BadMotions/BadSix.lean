module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadGate
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadSeven

@[expose] public section

/-! The two equivalent systems of extension tests after deleting
an external five-star and one of its degree-six neighbours. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
open FiveProof.Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {ℓ u v a b w : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

structure Six (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4)
    (u v a ℓ : Fin n) (M : Config n 4 →ₗ[ℝ] Mat4) where
  k : Gate G V S p u a ℓ M
  best : Best G V S p
  form : Form n
  L : Config n 4 →ₗ[ℝ] Mat4
  s : Star form G V S p u v L
  out : v ∉ S
  b : Fin n
  X : Config n 4 →ₗ[ℝ] Mat4
  hx : Anchor (nbr G (V.erase u) v) p b X

lemma make_six (k : Gate G V S p u a ℓ M) (c : Best G V S p) (hu : u ∈ V) (h : Five G V S u)
    (hv : v ∈ nbr G V u) (out : v ∉ S) (six : (nbr G V v).card = 6) :
    Nonempty (Six G V S p u v a ℓ M) := by
  obtain ⟨L,f⟩ := interpolation k.hp (show ((nbr G V u).erase v).card = 4 by
    rw [card_erase_of_mem hv,h.2])
  have eq : nbr G (V.erase u) v = (nbr G V v).erase u := by
    ext; simp only [nbr,mem_filter,mem_erase]; tauto
  have ad : u ∈ nbr G V v := mem_filter.mpr ⟨hu,(mem_filter.mp hv).2.symm⟩
  obtain ⟨b,X,hx⟩ := anchor_exists k.hp (show (nbr G (V.erase u) v).card = 5 by
    rw [eq,card_erase_of_mem ad,six])
  obtain ⟨form,hf⟩ := c.mark k.hp
  exact ⟨k,c,form,L,⟨c.toMinimal,hf,k.hp,hu,h.1,h.2,hv,f⟩,out,b,X,hx⟩

namespace Six
variable (d : Six G V S p u v a ℓ M)

abbrev W (G : Graph n) (T : Finset (Fin n)) (p : Config n 4)
    (ℓ a : Fin n) (M : Config n 4 →ₗ[ℝ] Mat4) :=
  FiveProof.motions G T p ⊓ LinearMap.ker (first p ℓ a M)

local notation "W₁" => W G (Finset.erase (V.erase u) v) p ℓ a M
local notation "B₁" => nbr G (V.erase u) v

def alpha := residual p d.b d.X

def beta (w : Fin n) : Config n 4 →ₗ[ℝ] Point 4 where
  toFun q := q w + (d.L q)ᵀ *ᵥ p w
  map_add' q r := by simp only [Pi.add_apply,map_add,transpose_add,add_mulVec]; abel
  map_smul' t q := by
    simp only [Pi.smul_apply,map_smul,transpose_smul,RingHom.id_apply,smul_add,smul_mulVec]

def K := W₁ ⊓ LinearMap.ker ((first p v d.b d.X).prod (second p v d.X))

lemma vertex (m : q ∈ W₁) : VertexMotion p q :=
  (show Motion (restrict G ((V.erase u).erase v)) p q from m.1).1

include d
lemma disjoint :
    Disjoint (nbr G V u) B₁ := Disjoint.mono (Subset.refl _)
      (filter_subset_filter _ (erase_subset _ _)) (d.s.disjoint_stars d.best d.out)

lemma W_of_motion (m : Motion (restrict G V) p q) : q ∈ W₁ :=
  ⟨restrict_motion (restrict_motion m u) v,(d.k.iff_aff q (restrict_motion m u)).mpr ⟨_,d.s.fitted m⟩⟩

lemma K_of_motion (m : Motion (restrict G V) p q) : q ∈ d.K := by
  have op := opposite d.k.hp d.hx.four.ge (d.hx.fit q) (i := v)
    (fun i hi => (restrict_motion m u).2 v i ⟨nbr_subset d.s.hw,mem_filter.mp (mem_erase.mp hi).2⟩)
  have z := (restrict_motion m u).2 v d.b ⟨nbr_subset d.s.hw,mem_filter.mp d.hx.mem⟩
  have t := m.1 v
  rw [sigma,op,polar_flip] at z
  rw [op,polar_flip,neg_eq_zero] at t
  refine ⟨d.W_of_motion m,Prod.ext ?_ t⟩
  change p v ⬝ᵥ (q d.b - d.X q *ᵥ p d.b) = 0
  rwa [dotProduct_sub,sub_eq_add_neg]

lemma extend (m : q ∈ d.K) :
    Motion (restrict G (V.erase u)) p (Function.update q v (d.L q *ᵥ p v)) := by
  let x := -((d.X q)ᵀ *ᵥ p v)
  have r : Motion (restrict G (V.erase u)) p (Function.update q v x) := by
    apply update_motion m.1.1
    · unfold x; rw [polar_flip,neg_eq_zero]
      exact congrArg Prod.snd (show (first p v d.b d.X q, second p v d.X q) = 0 from m.2)
    intro i hi
    unfold x
    rw [polar_flip]
    by_cases e : i = d.b
    · subst i
      have h : p v ⬝ᵥ (q d.b - d.X q *ᵥ p d.b) = 0 :=
        congrArg Prod.fst (show (first p v d.b d.X q, second p v d.X q) = 0 from m.2)
      rw [dotProduct_sub] at h
      linarith
    rw [d.hx.fit q i (mem_erase.mpr ⟨e,hi⟩),neg_add_cancel]
  have z : first p ℓ a M (Function.update q v x) = 0 := by
    rw [d.k.toAnchor.test_same (r := q) ℓ (fun i hi => Function.update_of_ne
      (fun e : i = v => d.out (e ▸ hi)) _ _)]
    exact m.1.2
  obtain ⟨A,f⟩ := (d.k.iff_aff _ r).mp z
  have eq : d.L q = A := fits_eq d.k.hp d.s.four.ge (d.s.fit q) (fun i hi => by
    simpa [(mem_erase.mp hi).1] using f i (mem_erase.mp hi).2)
  have h : x = d.L q *ᵥ p v := by simpa [eq] using f v d.s.hw
  rwa [← h]

lemma quadratic_zero (m : q ∈ d.K) : second p v d.L q = 0 := by
  simpa only [Function.update_self] using! (d.extend m).1 v

lemma beta_zero (m : q ∈ d.K) (hw : w ∈ B₁) :
    p v ⬝ᵥ d.beta w q = 0 := by
  have h := (d.extend m).2 v w ⟨nbr_subset d.s.hw,mem_filter.mp hw⟩
  rw [sigma,Function.update_self,Function.update_of_ne (mem_erase.mp (nbr_subset hw)).1] at h
  change p v ⬝ᵥ (q w + (d.L q)ᵀ *ᵥ p w) = 0
  rw [dotProduct_add,mulVec_transpose,dotProduct_comm (p v) (p w ᵥ* d.L q),← dotProduct_mulVec]
  exact h

lemma alpha_zero (m : q ∈ d.K) : p v ⬝ᵥ d.alpha q = 0 :=
  congrArg Prod.fst (show (first p v d.b d.X q, second p v d.X q) = 0 from m.2)

end Six
end Rigidity.E3.Bad
