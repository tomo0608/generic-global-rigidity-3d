module

public import Rigidity.Euclidean3.FivePoints.FiveProofGraftRigid

@[expose] public section

/-! The star on S together with a fixed triangle retains at least
two freedoms. The three edge values to a selected neighbour detect
all of them. -/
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

namespace Twin
variable (c : Twin d e)
include c

omit c in
lemma subD : Δ ⊆ J₀ := by
  intro i hi
  exact mem_erase.mpr ⟨(mem_erase.mp hi).1,old i (mem_erase.mp hi).2⟩

omit c in
include d e in
lemma subS : S ⊆ J₀ := by
  intro i hi
  exact mem_erase.mpr ⟨fun h => e.out (h ▸ hi),mem_erase.mpr ⟨fun h => d.out (h ▸ hi),
    mem_erase.mpr ⟨fun h => d.s.out (h ▸ hi),d.s.sub hi⟩⟩⟩

lemma oldsize : 5 ≤ (J₀).card := d.hx.size.ge.trans (card_le_card (fun _ k => c.oldB k))

lemma dim_old : finrank ℝ (cliqueSpace J₀ p) + 7 ≤ finrank ℝ (motions G J₀ p) := by
  have h := motion_excess d.k.hp c.oldsize G
  have t := erase_count G d.s.hv
  have l := erase_count G (nbr_subset d.s.hw)
  have mw : w ∈ J₁ := old _ c.leaves
  have k := erase_count G mw
  have x : nbr G J₁ w = B₂ := by
    ext i
    simp only [nbr,mem_filter,mem_erase]
    constructor
    · tauto
    rintro ⟨a,b⟩
    exact ⟨⟨fun eq => c.outside (mem_filter.mpr
      ⟨nbr_subset e.s.hw,by rw [← eq]; exact b.symm⟩),a⟩,b⟩
  rw [x,e.hx.size] at k
  rw [d.s.degreeFive] at t
  rw [d.hx.size] at l
  have z : rank G J₀ ≤ (edges G J₀).card := by
    rw [← euclideanRank_edges]
    exact rank_bound (filter_subset _ _)
  have a := d.s.count
  have b := card_erase_add_one mw
  have g := card_erase_add_one (nbr_subset d.s.hw)
  have y := card_erase_add_one d.s.hv
  omega

lemma exists_old (i j : Fin n) :
    ∃ q ∈ W₀, second p u M q = 0 ∧ sigma p q i j = 0 ∧
      (∀ k ∈ Δ, ∀ l ∈ Δ, k ≠ l → sigma p q k l = 0) ∧ q ∉ cliqueSpace J₀ p := by
  let A := W₀ ⊓ LinearMap.ker (second p u M)
  let C := A ⊓ LinearMap.ker (edgeForm p i j)
  let f := fun r : Fin n × Fin n => edgeForm p r.1 r.2
  obtain ⟨D,sub,z,k⟩ := finite_cut C f (pairs Δ)
  have sz : (pairs Δ).card = 3 := by
    have h := pairs_twice Δ
    rw [c.size] at h
    omega
  have s : (∑ j ∈ pairs Δ, finrank ℝ (C.map (f j))) ≤ 3 :=
    le_trans (sum_le_sum (g := fun _ => 1) (fun _ _ =>
      (Submodule.finrank_le _).trans (by simp))) (by simp [sz])
  have h := two_tests (A := motions G J₀ p) (B := A)
    (first p u a M) (second p u M) (fun q m g k => ⟨⟨m,g⟩,k⟩)
  have t : finrank ℝ A ≤ finrank ℝ C + 1 := by
    have y := map_null A (edgeForm p i j)
    have x : finrank ℝ (A.map (edgeForm p i j)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    unfold C
    omega
  have x := c.dim_old
  have out : ¬ D ≤ cliqueSpace J₀ p := fun a => by
    have := Submodule.finrank_mono a
    omega
  obtain ⟨q,m,nt⟩ := Set.not_subset.mp out
  refine ⟨q,(sub m).1.1,(sub m).1.2,(sub m).2,?_,nt⟩
  intro a ha b hb ne
  rcases lt_or_gt_of_ne ne with r|r
  · exact z q m (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,r⟩)
  exact (add_comm _ _).trans (z q m (b,a) (mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,r⟩))

lemma pinned (m : q ∈ W₀) (z : second p u M q = 0) (pin : Pinned Δ q)
    (b0 : ∀ j ∈ B₁, q j = 0) : q ∈ cliqueSpace J₀ p := by
  let r := Function.update q v 0
  have mr : r ∈ W₂ := by
    have o : Motion (restrict G ((J₂).erase v)) p q := by rw [erase_right_comm]; exact m.1
    refine ⟨update_motion o _ (dotProduct_zero _) ?_,?_⟩
    · intro j hj
      have g := mem_filter.mp hj
      rw [b0 _ (mem_filter.mpr ⟨(mem_erase.mp g.1).2,g.2⟩),dotProduct_zero,dotProduct_zero,add_zero]
    change first p u a M r = 0
    rw [d.k.test_same (r := q) u (fun i hi => Function.update_of_ne
      (fun e : i = v => d.out (e ▸ hi)) _ _)]
    exact m.2
  have eq : M r = M q := by
    apply fits_eq d.k.hp d.k.four.ge (d.k.fit r)
    intro i hi
    rw [← d.k.fit q i hi]
    exact Function.update_of_ne (fun h : i = v => d.out (h ▸ (mem_erase.mp hi).2)) _ _
  have zr : second p u M r = 0 := by
    change quadratic (M r) (p u) = 0
    rw [eq]; exact z
  have pr : Pinned Y₂ r := by
    intro i hi
    by_cases h : i = v
    · subst i; simp [r]
    obtain ⟨a,b⟩ := mem_erase.mp hi
    rw [show r i = q i from Function.update_of_ne h _ _,pin _ (mem_erase.mpr ⟨a,
      mem_erase.mpr ⟨h,b⟩⟩)]
  obtain ⟨_,K,sk,f⟩ := (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans e.big)).mp
    (e.graft_trivial c.jt mr zr pr)
  refine (clique_iff d.k.hp ((by decide : 4 ≤ 5).trans c.oldsize)).mpr
    ⟨(show Motion (restrict G J₀) p q from m.1).1,K,sk,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := mem_erase.mp hi
  obtain ⟨l,k⟩ := mem_erase.mp b
  simpa [r,l] using f i (mem_erase.mpr ⟨a,k⟩)

end Twin
end Six
end Rigidity.E3.FiveProof
