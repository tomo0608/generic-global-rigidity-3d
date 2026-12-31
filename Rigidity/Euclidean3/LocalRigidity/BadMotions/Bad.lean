module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadFinalSix
public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadAdjacent

@[expose] public section

/-! Jackson–Tanigawa, Theorem 4.4. A minimal bad set, chosen with
maximum marked degree sum, admits none of the three configurations
forced by the degree count. -/
noncomputable section
open Finset
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G : Graph n} {S V : Finset (Fin n)} {p : Config n 4}

theorem Best.six (hp : AlgebraicGeneric p) (c : Best G V S p) : ¬ CaseTwo G V S := by
  rintro ⟨u,hu,h,k⟩
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp k
  obtain ⟨hv,vo,sixv⟩ := mem_filter.mp hv
  obtain ⟨hw,wo,sixw⟩ := mem_filter.mp hw
  obtain ⟨L,f⟩ := interpolation hp (show ((nbr G V u).erase v).card = 4 by
    rw [card_erase_of_mem hv,h.2])
  obtain ⟨F,m⟩ := c.mark hp
  have s : Star F G V S p u v L := ⟨c.toMinimal,m,hp,hu,h.1,h.2,hv,f⟩
  obtain ⟨a,ℓ,M,g⟩ := s.gate
  obtain ⟨d⟩ := make_six g c hu h hv vo sixv
  obtain ⟨e⟩ := make_six g c hu h hw wo sixw
  exact d.impossible e ne

theorem jt44 : Source.jt44 := by
  by_contra bad
  obtain ⟨_,G,V,S,p,hp,c,_⟩ := obstruction bad
  obtain ⟨J,k⟩ := best_exists c
  rcases k.cases hp with h|h|⟨v,hv,out,d,large⟩
  · exact no_one _ _ _ _ hp k.toMinimal h
  · exact k.six hp h
  have l := k.seven hp hv out d
  omega

end Rigidity.E3.Bad
