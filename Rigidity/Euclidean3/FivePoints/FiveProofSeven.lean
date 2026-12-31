module

public import Rigidity.Euclidean3.FivePoints.FiveProofPlane

@[expose] public section

/-! Four low-rank evaluations of the pencil would all have the same
two-dimensional image. The two-position injectivity lemma excludes
this and forces three common leaves. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {p : Config n 4}

lemma four_span {X : Finset (Fin n)} (hp : AlgebraicGeneric p) (sz : 4 ≤ X.card)
    {Y : Type} [AddCommGroup Y] [Module ℝ Y] (f : Point 4 →ₗ[ℝ] Y) (T : Submodule ℝ Y)
    (m : ∀ a ∈ X, f (p a) ∈ T) (x : Point 4) : f x ∈ T := by
  by_contra out
  obtain ⟨g,one,zero⟩ := Rigidity.E3.Star.separator out
  let L := g.comp f
  let u : Point 4 := fun i => L (Pi.single i 1)
  have val (y : Point 4) : y ⬝ᵥ u = L y := by
    have e : (∑ i, y i • (Pi.single i 1 : Point 4)) = y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    calc
      _ = L (∑ i, y i • (Pi.single i 1 : Point 4)) := by simp [map_sum,dotProduct,u]
      _ = _ := by rw [e]
  have z := orthogonal_four hp sz u (fun i hi => (val _).trans (zero _ (m i hi)))
  have t := (val x).trans one
  rw [z,dotProduct_zero] at t
  exact zero_ne_one t

namespace Cluster
variable {G : Graph n} {S V U : Finset (Fin n)} {q : Config n 4}
  {i j w a b : Fin n} {L : Fin n → Config n 4 →ₗ[ℝ] Mat4}
local notation "K₀" => kernelSpace G V S U p w L i
local notation "F₀" => atLabel G V U p w L i
local notation "B₀" => cliqueSpace (Finset.erase (V \ U) w) p

lemma all_labels {X : Finset (Fin n)} (hp : AlgebraicGeneric p) (sz : 4 ≤ X.card)
    {T : Submodule ℝ (Output G V U w)} (h : ∀ a ∈ X, F₀ a q ∈ T) (j : Fin n) :
    F₀ j q ∈ T := by
  let f : Point 4 →ₗ[ℝ] Output G V U w :=
    { toFun := fun x => pencil G V U p w L i x q
      map_add' := by
        intro x y
        apply Prod.ext <;> funext l <;>
          simp only [pencil,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Prod.fst_add,Prod.snd_add,
            mulVec_add,add_dotProduct,dotProduct_add] <;> abel
      map_smul' := by
        intro t x
        apply Prod.ext <;> funext l <;>
          simp only [pencil,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,Prod.smul_fst,
            Prod.smul_snd,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_add,smul_sub,
            RingHom.id_apply] }
  exact four_span hp sz f T h (p j)

variable (c : Cluster G V S U p w L)
include c

lemma no_small_image (jt : Source.jt44) (hi : i ∈ U)
    (T : Submodule ℝ (Output G V U w)) (cap : finrank ℝ T ≤ 2)
    (sub : ∀ a, (K₀).map (F₀ a) ≤ T) : False := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < U.card by rw [c.size]; decide)
  obtain ⟨D,ds,z,k⟩ := finite_cut K₀ F₀ {a,b}
  have old : D ≤ B₀ := fun q m => c.two_positions jt hi ha hb ne (ds m)
    (z q m a (mem_insert_self _ _)) (z q m b (mem_insert_of_mem (mem_singleton_self _)))
  have le := Submodule.finrank_mono old
  have lo := c.ready_lower jt hi
  rw [← c.kernel_ready jt hi] at lo
  have x := Submodule.finrank_mono (sub a)
  have y := Submodule.finrank_mono (sub b)
  rw [sum_insert (by simp [ne]),sum_singleton] at k
  omega

lemma two_drop (jt : Source.jt44) (hi : i ∈ U) {X : Finset (Fin n)}
    (sz : X.card = 4) (out : w ∉ X)
    (low : ∀ a ∈ X, finrank ℝ ((K₀).map (F₀ a)) ≤ 2)
    (ha : a ∈ X) (hb : b ∈ X) : (K₀).map (F₀ a) ≤ (K₀).map (F₀ b) := by
  by_cases e : a = b
  · rw [e]
  let T := (X.erase a).erase b
  have tn : T.card = 2 := by
    rw [show T = (X.erase a).erase b from rfl,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e,hb⟩),
      card_erase_of_mem ha,sz]
  have ts : T ⊆ X := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have tw : w ∉ T := fun h => out (ts h)
  have t4 (j) (hj : j ∈ X) (no : j ∉ T) : 4 ≤ (insert w (insert j T)).card := by
    rw [card_insert_of_notMem (show w ∉ insert j T by
      simp [tw,show w ≠ j from fun eq => out (eq.symm ▸ hj)]),card_insert_of_notMem no,tn]
  have ta := t4 a ha (fun h => notMem_erase _ _ (mem_erase.mp h).2)
  have tb := t4 b hb (notMem_erase _ _)
  obtain ⟨D,ds,z,k⟩ := finite_cut K₀ F₀ T
  have sum : (∑ j ∈ T, finrank ℝ ((K₀).map (F₀ j))) ≤ 4 := by
    exact le_trans (sum_le_sum (fun j hj => low j (ts hj))) (by simp [tn])
  have hp := (c.stars i hi).hp
  have v (q) (m : q ∈ D) (j) (_hj : j ∈ X) (n : 4 ≤ (insert w (insert j T)).card)
      (H : Submodule ℝ (Output G V U w)) (k : F₀ j q ∈ H) (l : Fin _) : F₀ l q ∈ H := by
    apply all_labels hp n _ l
    intro x hx
    rcases mem_insert.mp hx with e' | h
    · rw [e',show F₀ w q = 0 from (ds m).2]
      exact H.zero_mem
    rcases mem_insert.mp h with rfl | g
    · exact k
    rw [z q m x g]
    exact H.zero_mem
  have tiny : D ⊓ LinearMap.ker (F₀ a) ≤ B₀ := by
    intro q h
    have f := v q h.1 a ha ta ⊥ (show F₀ a q = 0 from h.2)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < U.card by rw [c.size]; decide)
    exact c.two_positions jt hi hx hy ne (ds h.1) (f x) (f y)
  have eq : D.map (F₀ a) = (K₀).map (F₀ a) := by
    have l := Submodule.finrank_mono tiny
    have h := map_null D (F₀ a)
    have u := c.ready_lower jt hi
    rw [← c.kernel_ready jt hi] at u
    have t := low a ha
    have sub := Submodule.map_mono (f := F₀ a) ds
    exact Submodule.eq_of_le_of_finrank_eq sub (le_antisymm (Submodule.finrank_mono sub) (by omega))
  rw [← eq]
  rintro _ ⟨q,h,rfl⟩
  exact v q h b hb tb ((K₀).map (F₀ b)) ⟨q,ds h,rfl⟩ a


lemma no_four_drops (jt : Source.jt44) (hi : i ∈ U) {X : Finset (Fin n)}
    (sz : X.card = 4) (out : w ∉ X)
    (low : ∀ a ∈ X, ¬ Regular G V S U p w L i a) : False := by
  have cap (a) (ha : a ∈ X) : finrank ℝ ((K₀).map (F₀ a)) ≤ 2 := by
    have lt : (K₀).map (F₀ a) < imageAt G V S U p w L i :=
      lt_of_le_of_ne (c.image_sub jt hi _) (low a ha)
    have h := Submodule.finrank_lt_finrank_of_lt lt
    have t := c.rank_three jt hi
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < X.card by omega)
  apply c.no_small_image jt hi _ (cap b hb)
  rintro a _ ⟨q,m,rfl⟩
  exact all_labels (c.stars i hi).hp sz.ge
    (fun j hj => c.two_drop jt hi sz out cap hj hb ⟨_,m,rfl⟩) a

theorem impossible (jt : Source.jt44) : False := by
  obtain ⟨i,hi⟩ := c.nonempty
  let R := Regular G V S U p w L i
  let X := ((V.erase w).filter fun a => ¬ R a)
  have small : X.card ≤ 3 := by
    by_contra! h
    obtain ⟨T,sub,tn⟩ := exists_subset_card_eq (show 4 ≤ X.card from h)
    exact c.no_four_drops jt hi tn (fun k => notMem_erase _ _ (mem_filter.mp (sub k)).1)
      (fun a ha => (mem_filter.mp (sub ha)).2)
  have eq (j) (hj : j ∈ U) : ((nbr G V j).erase w).filter (fun a => ¬ R a) = X :=
    eq_of_subset_of_card_le (filter_subset_filter _ (erase_subset_erase _ (filter_subset _ _)))
      (small.trans (c.low_leaves jt hi hj))
  have big := c.low_leaves jt hi hi
  change 3 ≤ (((nbr G V i).erase w).filter fun a => ¬ R a).card at big
  rw [eq _ hi] at big
  have out : w ∉ X := fun k => notMem_erase _ _ (mem_filter.mp k).1
  apply c.no_four jt (B := insert w X) (by rw [card_insert_of_notMem out]; omega)
  intro j hj
  refine insert_subset (c.stars j hj).hw ?_
  rw [← eq _ hj]
  exact Subset.trans (filter_subset _ _) (erase_subset _ _)

end Cluster

theorem Minimal.seven {G : Graph n} {S V : Finset (Fin n)} (jt : Source.jt44)
    (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    {w : Fin n} (hv : w ∈ V) (out : w ∉ S) (d : (nbr G V w).card = 7) :
    ((nbr G V w).filter (Five G V S)).card ≤ 4 := by
  by_contra! big
  obtain ⟨_,_,k⟩ := c.cluster hp hv out d big
  exact k.impossible jt

end Rigidity.E3.FiveProof
