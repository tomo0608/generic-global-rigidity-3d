module

public import Rigidity.Euclidean3.Complexity.LinearAlgebra.CyclicSpokes

@[expose] public section

/-! A moving neighbour pair gives nontrivial extensions at a dense set
of centre positions. Hence the old motion space is neither affine on the
five neighbours nor trivial on any four of them. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Cyclic
open FiveProof FiveProof.Star
variable {n : ℕ} {G : Graph n} {V S : Finset (Fin n)} {p q r : Config n 4}
  {v i j w : Fin n} {A B : Mat4} {x y : Point 4} {L : Config n 4 →ₗ[ℝ] Mat4}

structure Moving (G : Graph n) (V : Finset (Fin n)) (v : Fin n) (p : Config n 4) : Prop where
  red : Redundant G V
  hp : AlgebraicGeneric p
  hv : v ∈ V
  five : (nbr G V v).card = 5
  move : ∀ y : Point 4, AlgebraicGeneric (Function.update p v y) →
    ∃ q, Motion (restrict G (V.erase v)) p q ∧ ¬ TrivialOn (nbr G V v) p q ∧
      ∃ x : Point 4, y ⬝ᵥ x = 0 ∧ ∀ i ∈ nbr G V v, p i ⬝ᵥ x + y ⬝ᵥ q i = 0

lemma moving_of_pair (red : Redundant G V) (hp : AlgebraicGeneric p)
    (hv : v ∈ V) (five : (nbr G V v).card = 5)
    (hi : i ∈ nbr G V v) (hj : j ∈ nbr G V v) (ne : i ≠ j)
    (bad : ¬ Closed G V i j) : Moving G V v p := by
  refine ⟨red,hp,hv,five,fun y hy => ?_⟩
  have nf : ¬ FixedPair {q | Motion (restrict G V) (Function.update p v y) q}
      (Function.update p v y) i j := by
    intro h
    obtain ⟨a,ha⟩ := generic_exists n
    exact bad (closed_restrict ha ((fixed_iff_closed hy ne).mp h) (mem_filter.mp hj).1)
  unfold FixedPair at nf
  push_neg at nf
  obtain ⟨q,m,k⟩ := nf
  change Motion (restrict G V) _ _ at m
  refine ⟨Function.update q v 0,⟨?_,?_⟩,?_,q v,by simpa using m.1 v,?_⟩
  · intro a
    by_cases h : a = v
    · subst a; simp
    simpa [h] using m.1 a
  · intro a b e
    simpa [sigma,(mem_erase.mp e.1).1,(mem_erase.mp e.2.1).1] using
      (restrict_motion m v).2 a b e
  · rintro ⟨K,sk,f⟩
    apply k
    have a := (mem_erase.mp (nbr_subset hi)).1
    have b := (mem_erase.mp (nbr_subset hj)).1
    have l : q i = K *ᵥ p i := by simpa [a] using f i hi
    have r : q j = K *ᵥ p j := by simpa [b] using f j hj
    rw [sigma,Function.update_of_ne a,Function.update_of_ne b,l,r]
    exact skew_pair sk _ _
  intro a ha
  obtain ⟨av,h⟩ := mem_filter.mp ha
  simpa [sigma,h.ne.symm] using m.2 a v ⟨av,hv,h.symm⟩

namespace Moving
variable (s : Moving G V v p)
include s

lemma nontrivial : ∃ q, Motion (restrict G (V.erase v)) p q ∧ ¬ TrivialOn (nbr G V v) p q ∧
    ∃ x : Point 4, p v ⬝ᵥ x = 0 ∧ ∀ i ∈ nbr G V v, p i ⬝ᵥ x + p v ⬝ᵥ q i = 0 :=
  s.move (p v) (by rw [Function.update_eq_self]; exact s.hp)

lemma four (hw : w ∈ nbr G V v) : ((nbr G V v).erase w).card = 4 := by
  rw [card_erase_of_mem hw,s.five]

lemma active (hw : w ∈ nbr G V v)
    (fix : ∀ q, Motion (restrict G (V.erase v)) p q → TrivialOn ((nbr G V v).erase w) p q) :
    False := by
  obtain ⟨q,m,nt,_⟩ := s.nontrivial
  obtain ⟨K,sk,f⟩ := fix q m
  apply nt
  refine ⟨K,sk,fun i hi => ?_⟩
  by_cases e : i = w
  · subst i
    apply sub_eq_zero.mp
    apply Four.dot_self_zero
    apply vary_eq s.hp v (dot_cont _) continuous_const
    intro y hy
    exact five_test s.red s.hv hw hy m f (skew_diag sk _)
  exact f i (mem_erase.mpr ⟨e,hi⟩)

lemma nonaffine (jt : Source.jt44)
    (aff : ∀ q, Motion (restrict G (V.erase v)) p q → AffineOn (nbr G V v) p q) :
    False := by
  obtain ⟨r,mr,nr,_⟩ := s.nontrivial
  obtain ⟨q,m,nt,span⟩ := affine_one_dim jt s.hp s.five
    (G := restrict G (V.erase v)) ⟨aff,r,mr,nr⟩
  obtain ⟨A,f⟩ := aff q m
  apply nt
  refine ⟨A,skew_of_quadratic ?_,f⟩
  apply vary_eq s.hp v (quad_cont _) continuous_const
  intro y hy
  obtain ⟨u,mu,nu,x,z,h⟩ := s.move y hy
  obtain ⟨t,K,sk,g⟩ := span _ mu
  have eq (i) (hi : i ∈ nbr G V v) : u i = K *ᵥ p i + t • (A *ᵥ p i) := by
    have l := g i hi
    rw [Pi.sub_apply,Pi.smul_apply,f _ hi] at l
    exact sub_eq_iff_eq_add.mp l
  have nz : t ≠ 0 := by
    rintro rfl
    exact nu ⟨K,sk,fun i hi => by simpa using eq i hi⟩
  have fit : Fits (nbr G V v) p u (K + t • A) := fun i hi => by
    rw [eq i hi,add_mulVec,smul_mulVec]
  rw [centre s.hp (by rw [s.five]; decide) fit h,polar_flip,neg_eq_zero,
    add_mulVec,smul_mulVec,dotProduct_add,skew_diag sk,zero_add,dotProduct_smul,
    smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left nz

end Moving
end Rigidity.E3.Cyclic
