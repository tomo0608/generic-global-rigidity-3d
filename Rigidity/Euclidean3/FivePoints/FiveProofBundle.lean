module

public import Rigidity.Euclidean3.FivePoints.FiveProofSpace

@[expose] public section

/-! Moving the five star centres independently provides five transverse
directions in addition to the original nontrivial motion. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {w : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}

lemma all_rules {ι : Type} [Finite ι] (hp : AlgebraicGeneric p) (v : Fin n) (a : Point 4)
    (q : Config n 4) (A : ι → Mat4) :
    ∃ R : Rule, ∃ dq : Config n 4, ∃ dA : ι → Mat4, (∀ i, R.mat (A i) (dA i)) ∧
      R.vec (p v) a ∧ (∀ i, i ≠ v → R.vec (p i) 0) ∧ ∀ i, R.vec (q i) (dq i) := by
  let y : (Fin n × Fin 4) ⊕ (ι × Fin 4 × Fin 4) → ℝ :=
    Sum.elim (flat q) (fun e => A e.1 e.2.1 e.2.2)
  let w := fun i : Fin n × Fin 4 => if i.1 = v then a i.2 else 0
  obtain ⟨R,u,h⟩ := Rule.direction hp w y
  choose d e using h
  let dq : Config n 4 := fun i k => d (.inl (i,k))
  let t : ι → Mat4 := fun l => .of fun i k => d (.inr (l,i,k))
  exact ⟨R,dq,t,fun l i k => e (.inr (l,i,k)),fun k => by simpa [flat,w] using u (v,k),
    fun i ne k => by simpa [flat,w,ne] using u (i,k),fun i k => e (.inl (i,k))⟩

namespace Cluster

def sectionSpace (G : Graph n) (V S U : Finset (Fin n)) (p : Config n 4)
    (w : Fin n) (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (T : Finset (Fin n)) :
    Submodule ℝ (Config n 4) where
  carrier := {q | q ∈ domain G (V \ U) S p ∧ (∀ i ∈ U, q w = L i q *ᵥ p w) ∧
    ∀ i ∈ T, quadratic (L i q) (p i) = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp,by simp [quadratic]⟩
  add_mem' := by
    rintro q r ⟨h,f,g⟩ ⟨k,a,b⟩
    refine ⟨Submodule.add_mem _ h k,fun i hi => ?_,fun i hi => ?_⟩
    · rw [Pi.add_apply,f i hi,a i hi,map_add,add_mulVec]
    rw [map_add,quadratic,add_mulVec,dotProduct_add,show p i ⬝ᵥ L i q *ᵥ p i = 0 from g i hi,zero_add]
    exact b i hi
  smul_mem' := by
    rintro t q ⟨h,f,g⟩
    refine ⟨Submodule.smul_mem _ t h,fun i hi => ?_,fun i hi => ?_⟩
    · rw [Pi.smul_apply,f i hi,map_smul,smul_mulVec]
    rw [map_smul,quadratic,smul_mulVec,dotProduct_smul,show p i ⬝ᵥ L i q *ᵥ p i = 0 from g i hi,smul_zero]

variable (c : Cluster G V S U p w L)
include c

lemma subS : S ⊆ (V \ U).erase w := by
  obtain ⟨i,hi⟩ := c.nonempty
  intro j hj
  exact mem_erase.mpr ⟨fun e => c.out (e ▸ hj),mem_sdiff.mpr ⟨(c.stars i hi).sub hj,
    fun h => (c.stars j h).out hj⟩⟩

lemma derivative (jt : Source.jt44) {i} (hi : i ∈ U) :
    ∃ r, r ∈ sectionSpace G V S U p w L (U.erase i) ∧ quadratic (L i r) (p i) ≠ 0 := by
  have s := c.stars i hi
  obtain ⟨q,m,nt⟩ := s.aff.2
  obtain ⟨K,f⟩ := s.aff.1 q m
  let x := polar (L i q) (p i)
  let A : Option (Fin n) → Mat4 := fun a => a.elim K (fun j => L j q)
  obtain ⟨R,dq,dA,da,dv,dp,d⟩ := all_rules s.hp i x q A
  let r := Function.update dq i 0
  have mr := derivative_delete (restrict_motion m i) dp d
  have dr (j) (ne : j ≠ i) : R.vec (q j) (r j) := by simpa [r,ne] using d j
  have e (j) (hj : j ∈ U) : R.mat (L j q) (L j r) := by
    have t := c.stars j hj
    have no : i ∉ (nbr G V j).erase w := fun k =>
      disjoint_left.mp (c.noutside jt hj) (mem_erase.mp k).2 hi
    have eq : L j r = dA (some j) := fits_eq s.hp t.four.ge (t.fit r)
      (derivative_fits (t.fit q) no dp d (da (some j)))
    rw [eq]
    exact da (some j)
  have sub : V \ U ⊆ V.erase i := fun a ha =>
    mem_erase.mpr ⟨fun k => (mem_sdiff.mp ha).2 (k.symm ▸ hi),(mem_sdiff.mp ha).1⟩
  refine ⟨r,⟨⟨⟨mr.1,fun a b g => mr.2 a b ⟨sub g.1,sub g.2.1,g.2.2⟩⟩,
    ⟨dA none,derivative_fits f s.out dp d (da none)⟩⟩,?_,?_⟩,?_⟩
  · intro j hj
    have t := c.stars j hj
    have a := Rule.vecEq (dr w s.ne) (Rule.mv (e j hj) (dp w s.ne)) (t.fitted jt m w t.hw)
    simpa using a
  · intro j hj
    obtain ⟨ne,k⟩ := mem_erase.mp hj
    have a := diff_quad (e j k) (dp j ne) (((c.stars j k).zero_tests m).2)
    simpa using a
  intro bad
  have a := diff_quad (e i hi) dv (s.zero_tests m).2
  rw [bad,zero_add] at a
  exact s.polar_ne jt m nt (Four.dot_self_zero a)

lemma lower (jt : Source.jt44) :
    finrank ℝ (cliqueSpace (V \ U) p) + 6 ≤ finrank ℝ (sectionSpace G V S U p w L ∅) := by
  let W := sectionSpace G V S U p w L
  have grow (T : Finset (Fin n)) (sub : T ⊆ U) :
      finrank ℝ (W T) + T.card ≤ finrank ℝ (W ∅) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T no ih =>
      have t := ih (Subset.trans (subset_insert _ _) sub)
      obtain ⟨r,m,nz⟩ := c.derivative jt (sub (mem_insert_self i T))
      have lt : W (insert i T) < W T := by
        refine lt_of_le_of_ne (fun q h => ⟨h.1,h.2.1,fun j hj => h.2.2 j (mem_insert_of_mem hj)⟩) ?_
        intro eq
        have inc := eq.ge
        have mr : r ∈ W T := ⟨m.1,m.2.1,fun j hj => m.2.2 j
          (mem_erase.mpr ⟨fun e => no (e ▸ hj),sub (mem_insert_of_mem hj)⟩)⟩
        exact nz ((inc mr).2.2 i (mem_insert_self i T))
      have k := Submodule.finrank_lt_finrank_of_lt lt
      rw [card_insert_of_notMem no]
      omega
  obtain ⟨i,hi⟩ := c.nonempty
  have s := c.stars i hi
  have sv : S ⊆ V \ U := Subset.trans c.subS (erase_subset _ _)
  have big : 4 ≤ (V \ U).card := by have := card_le_card sv; rw [s.size] at this; omega
  have lt : cliqueSpace (V \ U) p < W U := by
    refine lt_of_le_of_ne ?_ ?_
    · intro r hr
      obtain ⟨vert,K,sk,g⟩ := (clique_iff s.hp big).mp hr
      have eq (j) (hj : j ∈ U) : L j r = K := fits_eq s.hp (c.stars j hj).four.ge
        ((c.stars j hj).fit r) (fun k hk => g k (mem_erase.mp (c.leaves jt hj hk)).2)
      refine ⟨⟨⟨vert,fun a b e => ?_⟩,⟨K,fun a ha => g a (sv ha)⟩⟩,fun j hj => ?_,fun j hj => ?_⟩
      · rw [sigma,g _ e.1,g _ e.2.1]; exact skew_pair sk _ _
      · rw [eq j hj,g w c.wmem]
      rw [eq j hj]; exact skew_diag sk _
    intro eq
    have inc := eq.ge
    obtain ⟨q,m,nt⟩ := s.aff.2
    have h : q ∈ W U := ⟨⟨⟨m.1,fun a b e =>
      m.2 a b ⟨(mem_sdiff.mp e.1).1,(mem_sdiff.mp e.2.1).1,e.2.2⟩⟩,s.aff.1 q m⟩,
      fun j hj => (c.stars j hj).fitted jt m w (c.stars j hj).hw,
      fun j hj => ((c.stars j hj).zero_tests m).2⟩
    obtain ⟨K,sk,g⟩ := ((clique_iff s.hp big).mp (inc h)).2
    exact nt ⟨K,sk,fun a ha => g a (sv ha)⟩
  have a := grow U (Subset.refl _)
  have b := Submodule.finrank_lt_finrank_of_lt lt
  rw [c.size] at a
  change _ ≤ finrank ℝ (W ∅)
  omega

end Cluster
end Rigidity.E3.FiveProof
