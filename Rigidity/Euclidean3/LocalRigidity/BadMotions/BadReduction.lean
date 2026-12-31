module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadCount

@[expose] public section

/-! JT Proposition 5.10 and the reduction of Theorem 4.4 to the three
local exclusions. Degree-five vertices with neighbourhood exactly S
have no neighbours outside S, so the extra qualification is automatic. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}

def CaseOne (G : Graph n) (V S : Finset (Fin n)) : Prop :=
  ∃ i ∈ V, Five G V S i ∧ ∃ j ∈ nbr G V i, Five G V S j
def CaseTwo (G : Graph n) (V S : Finset (Fin n)) : Prop :=
  ∃ i ∈ V, Five G V S i ∧ 2 ≤ ((nbr G V i).filter fun j => j ∉ S ∧ (nbr G V j).card = 6).card
def CaseThree (G : Graph n) (V S : Finset (Fin n)) : Prop :=
  ∃ i ∈ V, i ∉ S ∧ (nbr G V i).card = 7 ∧ 5 ≤ ((nbr G V i).filter (Five G V S)).card

theorem Minimal.cases (hp : AlgebraicGeneric p) (c : Minimal G V S p) :
    CaseOne G V S ∨ CaseTwo G V S ∨ CaseThree G V S := by
  by_contra! bad
  obtain ⟨o,t,u⟩ := bad
  unfold CaseOne at o
  unfold CaseTwo at t
  unfold CaseThree at u
  push_neg at o t u
  exact c.count_contra hp (degree_limit c.sub c.size c.count (fun _ h e => c.outside hp h e)
    o (fun i h f => Nat.le_of_lt_succ (t _ h f)) (fun i h e d => Nat.le_of_lt_succ (u _ h e d)))

theorem obstruction (bad : ¬ Source.jt44) :
    ∃ (n : ℕ) (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4),
      AlgebraicGeneric p ∧ Minimal G V S p ∧ (CaseOne G V S ∨ CaseTwo G V S ∨ CaseThree G V S) := by
  unfold Source.jt44 at bad
  push_neg at bad
  obtain ⟨n,G,p,hp,S,sz,h⟩ := bad
  have eq : restrict G univ = G := by ext; simp [restrict]
  have c : Counter G univ S p := by
    refine ⟨subset_univ _,sz,?_⟩
    unfold motions
    rw [eq]
    exact Classical.or_iff_not_imp_left.mpr h
  obtain ⟨H,V,T,k⟩ := minimal_exists hp c
  exact ⟨_,_,_,_,_,hp,k,k.cases hp⟩

theorem jt44_of_exclusions
    (one : ∀ {n} (G : Graph n) V S p, AlgebraicGeneric p → Minimal G V S p → ¬ CaseOne G V S)
    (two : ∀ {n} (G : Graph n) V S p, AlgebraicGeneric p → Minimal G V S p → ¬ CaseTwo G V S)
    (three : ∀ {n} (G : Graph n) V S p, AlgebraicGeneric p → Minimal G V S p → ¬ CaseThree G V S) :
    Source.jt44 := by
  by_contra bad
  obtain ⟨_,G,V,S,p,hp,c,h⟩ := obstruction bad
  exact h.elim (one G V S p hp c) (fun k => k.elim (two G V S p hp c) (three G V S p hp c))

end Rigidity.E3.Bad
