module

public import Rigidity.Euclidean3.FivePoints.FiveProofAcross
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadTriangle

@[expose] public section

/-! Auxiliary stars on unused labels and a pinned version of the
exclusion of type B. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
open Star
variable {n : ℕ} {G : Graph n} {S V T : Finset (Fin n)} {p q r : Config n 4}
  {u v a b w i j : Fin n} {M : Config n 4 →ₗ[ℝ] Mat4}

variable {D : Finset (Fin n)} {ρ : ℝ}

lemma forbid (jt : Source.jt44) (hp : AlgebraicGeneric p) (dc : D.card = 3)
    (ad : a ∉ D) (bd : b ∉ D) (ne : a ≠ b)
    (fix : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → FixedPair {q | Motion G p q} p i j)
    (nz : ρ ≠ 0) (rat : ∀ q, Motion G p q → Pinned D q → q b = ρ • q a)
    (m : Motion G p q) (pin : Pinned D q) : q a = 0 := by
  by_contra active
  let T := insert a (insert b D)
  have sz : T.card = 5 := by simp [T,ne,ad,bd,dc]
  have e : T \ {a,b} = D := by
    ext i
    by_cases e : i = a
    · subst i; simp [ad]
    by_cases g : i = b
    · subst i; simp [bd]
    simp [T,e,g]
  apply (jt G p hp T sz).2
  refine ⟨a,mem_insert_self _ _,b,mem_insert_of_mem (mem_insert_self _ _),ne,?_⟩
  dsimp only
  rw [e]
  exact ⟨fix,⟨ρ,nz,rat⟩,q,m,pin,active⟩

def graft (G : Graph n) (u : Fin n) (S : Finset (Fin n)) : Graph n :=
  G ⊔ SimpleGraph.fromRel (fun i j => i = u ∧ j ∈ S)

lemma graft_iff : Motion (graft G u S) p q ↔
    Motion G p q ∧ ∀ i ∈ S, sigma p q u i = 0 := by
  constructor
  · intro m
    refine ⟨⟨m.1,fun i j h => m.2 i j (.inl h)⟩,fun i hi => ?_⟩
    by_cases t : i = u
    · subst i; simp [sigma,m.1 u]
    exact m.2 u i (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨Ne.symm t,.inl ⟨rfl,hi⟩⟩))
  rintro ⟨m,h⟩
  refine ⟨m.1,fun i j t => ?_⟩
  rcases t with l|l
  · exact m.2 i j l
  rcases (SimpleGraph.fromRel_adj _ _ _).mp l with ⟨_,⟨rfl,g⟩|⟨rfl,g⟩⟩
  · exact h _ g
  simpa only [sigma,add_comm] using h _ g

def completeOn (G : Graph n) (D : Finset (Fin n)) : Graph n :=
  G ⊔ SimpleGraph.fromRel (fun i j => i ∈ D ∧ j ∈ D)

lemma complete_iff : Motion (completeOn G D) p q ↔
    Motion G p q ∧ ∀ i ∈ D, ∀ j ∈ D, i ≠ j → sigma p q i j = 0 := by
  constructor
  · intro m
    exact ⟨⟨m.1,fun i j h => m.2 i j (.inl h)⟩,fun i hi j hj ne =>
      m.2 i j (.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,.inl ⟨hi,hj⟩⟩))⟩
  rintro ⟨m,h⟩
  refine ⟨m.1,fun i j t => ?_⟩
  rcases t with l|l
  · exact m.2 i j l
  obtain ⟨ne,g⟩ := (SimpleGraph.fromRel_adj _ _ _).mp l
  obtain ⟨a,b⟩ := g.elim id And.symm
  exact h i a j b ne

def aux (G : Graph n) (T D S : Finset (Fin n)) (u : Fin n) :=
  graft (completeOn (restrict G T) D) u S

lemma aux_fixed (i) (hi : i ∈ D) (j) (hj : j ∈ D) (ne : i ≠ j) :
    FixedPair {q | Motion (aux G T D S u) p q} p i j :=
  fun _ m => (complete_iff.mp (graft_iff.mp m).1).2 i hi j hj ne

lemma aux_old (k : Anchor S p a M) (m : Motion (aux G T D S u) p q) :
    q ∈ Six.W G T p u a M ∧ second p u M q = 0 := by
  obtain ⟨old,h⟩ := graft_iff.mp m
  have op := opposite k.hp k.four.ge (k.fit q) (i := u)
    (fun i hi => h i (mem_erase.mp hi).2)
  have z := h a k.mem
  have x := m.1 u
  rw [sigma,op,polar_flip] at z
  rw [op,polar_flip,neg_eq_zero] at x
  refine ⟨⟨(complete_iff.mp old).1,?_⟩,x⟩
  change p u ⬝ᵥ (q a - M q *ᵥ p a) = 0
  rwa [dotProduct_sub,sub_eq_add_neg]

lemma aux_new (k : Anchor S p a M) (out : u ∉ T) (no : u ∉ S) (ds : D ⊆ T)
    (m : q ∈ Six.W G T p u a M) (z : second p u M q = 0)
    (fix : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → sigma p q i j = 0) :
    ∃ r, Motion (aux G T D S u) p r ∧ ∀ i ∈ T, r i = q i := by
  let r := Function.update q u (-((M q)ᵀ *ᵥ p u))
  have old (i) (hi : i ∈ T) : r i = q i := Function.update_of_ne (fun e : i = u => out (e ▸ hi)) _ _
  have g : Motion (restrict G T) p q := m.1
  refine ⟨r,graft_iff.mpr ⟨complete_iff.mpr ⟨⟨?_,?_⟩,?_⟩,?_⟩,old⟩
  · intro i
    by_cases e : i = u
    · subst i
      unfold r
      rw [Function.update_self,polar_flip,neg_eq_zero]
      exact z
    rw [show r i = q i from Function.update_of_ne e _ _,g.1 i]
  · intro i j h
    rw [sigma,old i h.1,old j h.2.1]
    exact g.2 i j h
  · intro i hi j hj ne
    rw [sigma,old i (ds hi),old j (ds hj)]
    exact fix i hi j hj ne
  intro i hi
  unfold r
  rw [sigma,Function.update_self,Function.update_of_ne (show i ≠ u from fun h => no (h ▸ hi)),
    polar_flip]
  by_cases e : i = a
  · subst i
    have t : p u ⬝ᵥ (q a - M q *ᵥ p a) = 0 := m.2
    rw [dotProduct_sub] at t
    linarith
  rw [k.fit q i (mem_erase.mpr ⟨e,hi⟩),add_neg_cancel]

end Rigidity.E3.FiveProof
