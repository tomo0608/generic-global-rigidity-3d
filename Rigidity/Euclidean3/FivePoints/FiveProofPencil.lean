module

public import Rigidity.Euclidean3.FivePoints.FiveProofBundle

@[expose] public section

/-! Linear tests for extension at the middle vertex. The two coordinates
of the target record agreement of the star values and the two remaining
incident edges. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof.Cluster
variable {n : ℕ} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {i w : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}

abbrev Output (G : Graph n) (V U : Finset (Fin n)) (w : Fin n) :=
  (↥U → Point 4) × (nbr G (V \ U) w → ℝ)

def pencil (G : Graph n) (V U : Finset (Fin n)) (p : Config n 4) (w : Fin n)
    (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (i : Fin n) (y : Point 4) :
    Config n 4 →ₗ[ℝ] Output G V U w where
  toFun q := (fun j => L j q *ᵥ y - L i q *ᵥ y,
    fun b => y ⬝ᵥ q b + p b ⬝ᵥ L i q *ᵥ y)
  map_add' := by
    intro q r
    apply Prod.ext <;> funext j <;>
      simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,map_add,add_mulVec,dotProduct_add] <;> abel
  map_smul' := by
    intro t q
    apply Prod.ext <;> funext j <;>
      simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,map_smul,smul_mulVec,
        dotProduct_smul,smul_add,smul_sub,RingHom.id_apply]

def kernelSpace (G : Graph n) (V S U : Finset (Fin n)) (p : Config n 4)
    (w : Fin n) (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (i : Fin n) :=
  domain G ((V \ U).erase w) S p ⊓ LinearMap.ker (pencil G V U p w L i (p w))

def ready (G : Graph n) (V S U : Finset (Fin n)) (p : Config n 4)
    (w : Fin n) (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (i : Fin n) :=
  kernelSpace G V S U p w L i ⊓ LinearMap.ker (Star.second p w (L i))

variable (c : Cluster G V S U p w L)
include c

lemma old_trivial (jt : Source.jt44) {K : Mat4} (f : Fits ((V \ U).erase w) p q K)
    (hi : i ∈ U) : L i q = K := fits_eq (c.stars i hi).hp (c.stars i hi).four.ge
      ((c.stars i hi).fit q) (fun j hj => f j (c.leaves jt hi hj))

lemma clique_le (jt : Source.jt44) (hi : i ∈ U) :
    cliqueSpace ((V \ U).erase w) p ≤ ready G V S U p w L i := by
  intro q h
  have s := c.stars i hi
  have big : 4 ≤ ((V \ U).erase w).card := by
    have := card_le_card c.subS; rw [s.size] at this; omega
  obtain ⟨vert,K,sk,f⟩ := (clique_iff s.hp big).mp h
  have eq := c.old_trivial jt f hi
  refine ⟨⟨⟨⟨vert,fun a b e => ?_⟩,⟨K,fun a ha => f a (c.subS ha)⟩⟩,?_⟩,?_⟩
  · rw [sigma,f _ e.1,f _ e.2.1]; exact skew_pair sk _ _
  · apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · funext j
      change L j q *ᵥ p w - L i q *ᵥ p w = 0
      rw [eq,c.old_trivial jt f j.property,sub_self]
    funext b
    change p w ⬝ᵥ q b + p b ⬝ᵥ L i q *ᵥ p w = 0
    rw [eq,f b (nbr_subset b.property)]
    exact skew_pair sk _ _
  change quadratic (L i q) (p w) = 0
  rw [eq]
  exact skew_diag sk _

lemma section_le (hi : i ∈ U) :
    sectionSpace G V S U p w L ∅ ≤ ready G V S U p w L i := by
  intro q h
  have m : Motion (restrict G (V \ U)) p q := h.1.1
  have f := h.2.1
  refine ⟨⟨⟨restrict_motion m w,h.1.2⟩,?_⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · funext j
      change L j q *ᵥ p w - L i q *ᵥ p w = 0
      rw [← f i hi,← f j j.property,sub_self]
    funext b
    change p w ⬝ᵥ q b + p b ⬝ᵥ L i q *ᵥ p w = 0
    rw [← f i hi]
    exact m.2 _ _ ⟨c.wmem,mem_filter.mp b.property⟩
  change quadratic (L i q) (p w) = 0
  rw [quadratic,← f i hi]
  exact m.1 _

lemma ready_lower (jt : Source.jt44) (hi : i ∈ U) :
    finrank ℝ (cliqueSpace ((V \ U).erase w) p) + 6 ≤
      finrank ℝ (ready G V S U p w L i) := by
  let W := sectionSpace G V S U p w L ∅
  let K := cliqueSpace ((V \ U).erase w) p
  have s := c.stars i hi
  have big : 4 ≤ ((V \ U).erase w).card := by
    have := card_le_card c.subS; rw [s.size] at this; omega
  have inter : W ⊓ K ≤ cliqueSpace (V \ U) p := by
    intro q h
    obtain ⟨vert,A,sk,f⟩ := (clique_iff s.hp big).mp h.2
    refine (clique_iff s.hp (big.trans (card_le_card (erase_subset _ _)))).mpr
      ⟨vert,A,sk,fun j hj => ?_⟩
    by_cases e : j = w
    · subst j; rw [h.1.2.1 i hi,c.old_trivial jt f hi]
    exact f _ (mem_erase.mpr ⟨e,hj⟩)
  have dims := Submodule.finrank_sup_add_finrank_inf_eq W K
  have sub : W ⊔ K ≤ ready G V S U p w L i := sup_le (c.section_le hi) (c.clique_le jt hi)
  have le := Submodule.finrank_mono sub
  have cap := Submodule.finrank_mono inter
  have lo := c.lower jt
  change _ ≤ finrank ℝ W at lo
  change finrank ℝ K + 6 ≤ _
  omega

end Rigidity.E3.FiveProof.Cluster
