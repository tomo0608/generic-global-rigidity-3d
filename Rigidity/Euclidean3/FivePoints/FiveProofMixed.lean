module

public import Rigidity.Euclidean3.FivePoints.FiveProofSecond

@[expose] public section

/-! Mixed derivative identities and the rank-drop test at a leaf. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof.Cluster
variable {n : ℕ} {G : Graph n} {S V U : Finset (Fin n)} {p q r t : Config n 4}
  {i j w a b : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}

def Regular (G : Graph n) (V S U : Finset (Fin n)) (p : Config n 4) (w : Fin n)
    (L : Fin n → Config n 4 →ₗ[ℝ] Mat4) (i a : Fin n) :=
  (kernelSpace G V S U p w L i).map (atLabel G V U p w L i a) = imageAt G V S U p w L i

variable (c : Cluster G V S U p w L)
include c
local notation "E₀" => domain G (Finset.erase (V \ U) w) S p
local notation "K₀" => kernelSpace G V S U p w L i
local notation "F₀" => atLabel G V U p w L i
local notation "P₀" => pairForm p L j
local notation "H₀" => Star.second p w (L j)

lemma mixed_lift (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U) (aw : a ≠ w)
    (m : q ∈ K₀) (mr : r ∈ E₀) (mt : t ∈ E₀)
    (e : F₀ w r = F₀ a q) (k : F₀ w t = F₀ b q) :
    ∃ s ∈ E₀, F₀ w s = F₀ b r + F₀ a t ∧ H₀ s = P₀ w b r + P₀ w a t - P₀ a b q := by
  let Q : Bool → Config n 4 := fun l => if l then r else q
  have hq (l) : Q l ∈ E₀ := by cases l; exact m.1; exact mr
  obtain ⟨R,dw,dp,h⟩ := c.simultaneous Q hq (p b)
  obtain ⟨u,du⟩ := h false
  obtain ⟨v,dv⟩ := h true
  change Change G V S U p w L R q u at du
  change Change G V S U p w L R r v at dv
  have d : F₀ b q = -F₀ w u := varied_pencil hi m dw dp du.value du.matrix
  have z : t + u ∈ K₀ := by
    refine ⟨Submodule.add_mem _ mt du.mem,?_⟩
    change F₀ w (t + u) = 0
    rw [map_add,k,d,neg_add_cancel]
  have y : F₀ a (t+u) ∈ imageAt G V S U p w L i := c.image_sub jt hi _ ⟨_,z,rfl⟩
  obtain ⟨l,ml,hl⟩ := y
  change F₀ w l = F₀ a (t + u) at hl
  have f := diff_equation hi du dv dp dw aw e
  have g := diff_quadratic hj du dv dp dw aw (c.first_order jt hi hj m mr e)
  have x := c.first_order jt hi hj z ml hl
  refine ⟨l-v,Submodule.sub_mem _ ml dv.mem,?_,?_⟩
  · rw [map_sub,hl,map_add,← f]
    abel
  rw [map_sub,x,map_add]
  linarith

lemma zeros_pair (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U) (aw : a ≠ w)
    (m : q ∈ K₀) (za : F₀ a q = 0) (zb : F₀ b q = 0) : P₀ a b q = 0 := by
  obtain ⟨s,h,e,k⟩ := c.mixed_lift jt hi hj aw m (Submodule.zero_mem E₀)
    (Submodule.zero_mem E₀) ((map_zero _).trans za.symm) ((map_zero _).trans zb.symm)
  simp only [map_zero,add_zero,zero_sub] at e k
  have t : s ∈ K₀ := ⟨h,e⟩
  have z : H₀ s = 0 := zero_quad (show s ∈ ready G V S U p w L i by
    rw [← c.kernel_ready jt hi]; exact t) hj
  rw [z,eq_comm,neg_eq_zero] at k
  exact k

lemma bridge (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U)
    (ha : a ∈ (nbr G V j).erase w) (reg : Regular G V S U p w L i a) (mr : r ∈ E₀) :
    ∃ s ∈ E₀, F₀ w s = F₀ a r ∧ H₀ s = P₀ w a r := by
  have y : F₀ w r ∈ imageAt G V S U p w L i := ⟨r,mr,rfl⟩
  rw [← reg] at y
  obtain ⟨q,m,e⟩ := y
  obtain ⟨s,h,f,g⟩ := c.mixed_lift jt hi hj (mem_erase.mp ha).1 m mr mr e.symm e.symm
  have v := (show Motion (restrict G ((V \ U).erase w)) p q from m.1.1).1 a
  rw [(c.stars j hj).fit q a ha] at v
  have z : P₀ a a q = 0 := by
    change p a ⬝ᵥ L j q *ᵥ p a + p a ⬝ᵥ L j q *ᵥ p a = 0
    rw [v,add_zero]
  refine ⟨(2:ℝ)⁻¹ • s,Submodule.smul_mem _ _ h,?_,?_⟩
  · rw [map_smul,f,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [map_smul,smul_eq_mul,g,z]
  ring

lemma regular_pair (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U)
    (ha : a ∈ (nbr G V j).erase w) (hb : b ∈ (nbr G V j).erase w)
    (ra : Regular G V S U p w L i a) (rb : Regular G V S U p w L i b)
    (m : q ∈ K₀) : P₀ a b q = 0 := by
  obtain ⟨r,mr,e⟩ := (show F₀ a q ∈ imageAt G V S U p w L i from c.image_sub jt hi _ ⟨q,m,rfl⟩)
  obtain ⟨t,mt,k⟩ := (show F₀ b q ∈ imageAt G V S U p w L i from c.image_sub jt hi _ ⟨q,m,rfl⟩)
  obtain ⟨s,h,f,g⟩ := c.mixed_lift jt hi hj (mem_erase.mp ha).1 m mr mt e k
  obtain ⟨u,l,x,y⟩ := c.bridge jt hi hj hb rb mr
  obtain ⟨v,o,d,n⟩ := c.bridge jt hi hj ha ra mt
  have z : s - (u+v) ∈ K₀ := by
    refine ⟨Submodule.sub_mem _ h (Submodule.add_mem _ l o),?_⟩
    change F₀ w (s - (u+v)) = 0
    rw [map_sub,map_add,f,x,d,sub_self]
  have a' : H₀ (s - (u+v)) = 0 := zero_quad (show s - (u+v) ∈ ready G V S U p w L i by
    rw [← c.kernel_ready jt hi]; exact z) hj
  rw [map_sub,map_add,g,y,n] at a'
  linarith

lemma low_leaves (jt : Source.jt44) (hi : i ∈ U) (hj : j ∈ U) :
    3 ≤ (((nbr G V j).erase w).filter fun a => ¬ Regular G V S U p w L i a).card := by
  have th := c.stars j hj
  have cnt := card_filter_add_card_filter_not (s := (nbr G V j).erase w)
    (Regular G V S U p w L i)
  rw [th.four] at cnt
  by_contra! small
  obtain ⟨a,h,b,g,ne⟩ := one_lt_card.mp (show 1 < (((nbr G V j).erase w).filter
    (Regular G V S U p w L i)).card by omega)
  obtain ⟨ha,ra⟩ := mem_filter.mp h
  obtain ⟨hb,rb⟩ := mem_filter.mp g
  obtain ⟨q,m,nt⟩ := th.aff.2
  have k : q ∈ sectionSpace G V S U p w L ∅ :=
    ⟨⟨⟨m.1,fun a b e =>
      m.2 a b ⟨(mem_sdiff.mp e.1).1,(mem_sdiff.mp e.2.1).1,e.2.2⟩⟩,th.aff.1 q m⟩,
      fun j hj => (c.stars j hj).fitted jt m w (c.stars j hj).hw,by simp⟩
  have bad := th.neighbour_nontrivial th.hp th.hv th.out m nt (Subset.refl _) nbr_subset
    (by rw [th.degreeFive]; decide)
  apply moving_pair jt th.hp th.degreeFive
    (th.transfer jt th.hp th.hv ⟨th.out,th.degreeFive⟩).1 m bad
    (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne
  rw [sigma,th.fit q a ha,th.fit q b hb]
  exact c.regular_pair jt hi hj ha hb ra rb (c.section_le hi k).1

end Rigidity.E3.FiveProof.Cluster
