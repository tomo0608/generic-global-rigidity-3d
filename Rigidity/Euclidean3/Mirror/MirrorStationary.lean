module

public import Rigidity.Euclidean3.Mirror.MirrorCut

@[expose] public section

/-! Section 8. The stationary two-plane condition implies mirror exclusion.
Only derivatives in rank-one symmetric directions are needed. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Mirror
variable {n : ℕ} {G : Graph n} {V W : Finset (Fin n)} {v a b : Fin n}
    {y r : Config n 4} {p : Config n 3}

def plane (r : Config n 4) (a b : Fin n) : Submodule ℝ (Point 4) :=
  Submodule.span ℝ {r a,r b}

lemma plane_bound (r : Config n 4) (a b : Fin n) :
    Module.finrank ℝ (plane r a b) ≤ 2 := by
  refine (finrank_span_le_card (R := ℝ) ({r a,r b} : Set (Point 4))).trans ?_
  by_cases e : r a = r b <;> simp [e]

/-- A pinned motion, with the two independent evaluations of Lemma 15.
For a variation of the homogeneous points, the derivative of the
normalization at a,b fixes the remaining scalar ambiguity. -/
structure Pencil (G : Graph n) (V W : Finset (Fin n)) (y r : Config n 4)
    (a b : Fin n) : Prop where
  motion : Motion (restrict G V) y r
  left : a ∈ W
  right : b ∈ W
  ab : y a ⬝ᵥ r b ≠ 0
  ba : y b ⬝ᵥ r a ≠ 0
  pins : 3 ≤ (W.filter fun i => r i = 0).card
  inside : ∀ i ∈ W, r i ∈ plane r a b

structure Stationary (G : Graph n) (V W : Finset (Fin n)) (y r : Config n 4)
    (a b : Fin n) : Prop extends Pencil G V W y r a b where
  vary : ∀ L : Form, ∃ d, Variation G V y r (plane r a b) L d ∧
    y b ⬝ᵥ d a + L (r b) * L (r a) = 0 ∧
    ∀ i ∈ W, r i ≠ 0 → ∀ j ∈ ({a,b} : Finset (Fin n)),
      sigma y d i j + 2 * L (r i) * L (r j) = 0

lemma Pencil.separate (h : Pencil G V W y r a b) {x : Point 4}
    (m : x ∈ plane r a b) (l : y a ⬝ᵥ x = 0) (k : y b ⬝ᵥ x = 0) : x = 0 := by
  obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp m
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,h.motion.1 a,h.motion.1 b,mul_zero,add_zero,zero_add] at l k
  rw [(mul_eq_zero.mp l).resolve_right h.ab,(mul_eq_zero.mp k).resolve_right h.ba,
    zero_smul,zero_smul,add_zero]

lemma Stationary.boundary (h : Stationary G V W y r a b) (ws : W ⊆ V)
    (L : Form) (orth : ∀ x ∈ plane r a b, L x = 0) :
    ∃ d, Variation G V y r (plane r a b) L d ∧ Pinned W d := by
  obtain ⟨d,m,e,cl⟩ := h.vary L
  have zero (i) (hi : i ∈ W) := orth _ (h.inside i hi)
  have mem (i) (hi : i ∈ W) := m.plane i (ws hi) (h.inside i hi)
  have va (i) (hi : i ∈ W) : y i ⬝ᵥ d i = 0 := by
    simpa only [zero i hi,zero_mul,add_zero] using m.vertex i
  have edge (i) (hi : i ∈ W) (ni : r i ≠ 0) (j) (hj : j ∈ ({a,b} : Finset _)) :
      y i ⬝ᵥ d j + y j ⬝ᵥ d i = 0 := by
    simpa only [sigma,zero i hi,mul_zero,zero_mul,add_zero] using cl i hi ni j hj
  have da : d a = 0 := h.separate (mem a h.left) (va a h.left)
    (by simpa only [zero a h.left,mul_zero,add_zero] using e)
  have na : r a ≠ 0 := fun z => h.ba (by rw [z,dotProduct_zero])
  have db : d b = 0 := h.separate (mem b h.right) (by
    simpa only [da,dotProduct_zero,add_zero] using edge a h.left na b (by simp)) (va b h.right)
  refine ⟨d,m,fun i hi => ?_⟩
  by_cases ni : r i = 0
  · exact m.zero i (ws hi) ni
  apply h.separate (mem i hi)
  · simpa only [da,dotProduct_zero,zero_add] using edge i hi ni a (by simp)
  simpa only [db,dotProduct_zero,zero_add] using edge i hi ni b (by simp)

theorem Stationary.extend {M : StressMatrix n} {c : Fin n → ℝ}
    (hp : AlgebraicGeneric p) (nc : ∀ i, c i ≠ 0)
    (s : Stress (fill G {v}) (V.erase v) p M) (pos : M.PosSemidef)
    (rk : M.rank = (V.erase v).card - 4) (big : 4 ≤ (nbr G V v).card)
    (h : Stationary G (V.erase v) (nbr G V v) (homogenize p c) r a b) :
    ∀ i ∈ V.erase v, r i ∈ plane r a b := by
  intro i hi
  by_contra out
  obtain ⟨L,li,orth⟩ := Star.separator out
  obtain ⟨d,m,pin⟩ := h.boundary nbr_subset L orth
  have zero (j) (hj : j ∈ nbr G V v) := orth _ (h.inside _ hj)
  apply (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [← li]
  apply vanish (d := d) hp s pos rk nc nbr_subset big zero _ i hi
  intro j hj k hk adj
  have diag (e : j = k) : sigma (homogenize p c) d j k + 2 * L (r j) * L (r k) = 0 := by
    subst k
    unfold sigma
    linear_combination 2 * m.vertex j
  rcases adj with eq | ⟨_,path⟩
  · exact diag eq
  rcases via_single path with eq|edge|⟨jv,vk⟩
  · exact diag eq
  · exact m.edge j hj k hk edge
  have mj : j ∈ nbr G V v := mem_filter.mpr ⟨(mem_erase.mp hj).2,jv.symm⟩
  have mk : k ∈ nbr G V v := mem_filter.mpr ⟨(mem_erase.mp hk).2,vk⟩
  simp [sigma,pin j mj,pin k mk,zero j mj]

theorem exclude (cgt : Source.cgt210) (s : OneStep G V v)
    (big : 5 ≤ (nbr G V v).card)
    (h : ∀ y : Config n 4, AlgebraicGeneric y →
      ∃ r a b, Stationary G (V.erase v) (nbr G V v) y r a b) :
    ¬ GGR (fill G {v}) (V.erase v) := by
  intro hg
  obtain ⟨p,hp,M,st,pos,rk⟩ := generic_psd cgt (big.trans (card_le_card nbr_subset)) hg
  obtain ⟨c,hy,nc⟩ := generic_scale hp
  obtain ⟨r,a,b,e⟩ := h _ hy
  exact contradiction s.1.2.1 s.1.1 hy e.motion ((filter_subset _ _).trans nbr_subset)
    e.pins (fun _ hi => (mem_filter.mp hi).2) (nbr_subset e.left) (nbr_subset e.right)
    e.ba e.ab (plane_bound _ _ _) (e.extend hp nc st pos rk (by omega))
    (fun L => (e.vary L).imp fun _ m => m.1)

end Rigidity.E3.Mirror
