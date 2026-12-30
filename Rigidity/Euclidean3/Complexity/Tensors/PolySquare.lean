import Rigidity.Euclidean3.Complexity.Tensors.PolySquareSystem

/-! The natural indices used by the power routine implement the
ordered Schur queries, including the direct term of exponent one. -/
noncomputable section
namespace Rigidity.E3.Poly
variable (r c a : ℕ) (B : Table) (A : Triple) (z : (normalizedSystem r c a B A).PowerQuery)

theorem queryHit_iff_tableHit (x : State) :
    (normalizedSystem r c a B A).queryHit z ⟨x.dims,tablePoint a x.dims x.data⟩ ↔
      TableHit (squareSize r c B) a 0 (squareTriple r c B A)
        (z.1.val+1) z.2.1.val (r+z.2.2.val) x := by
  rw [PC.System.queryHit,square_powerHit]
  constructor
  · exact fun hit => ⟨_,_,squareEquiv_output r c B z.2.1,squareEquiv_input r c B z.2.2,hit⟩
  rintro ⟨i,j,hi,hj,hit⟩
  have ei : i = squareEquiv r c B (.inl z.2.1) :=
    Fin.ext (hi.trans (squareEquiv_output r c B z.2.1).symm)
  have ej : j = squareEquiv r c B (.inr (.inr z.2.2)) :=
    Fin.ext (hj.trans (squareEquiv_input r c B z.2.2).symm)
  rwa [ei,ej] at hit

theorem queryHit_possible (h : ∃ y, (normalizedSystem r c a B A).queryHit z y) :
    PossibleHit (squareSize r c B) a 0 (squareTriple r c B A)
      (z.1.val+1) z.2.1.val (r+z.2.2.val) := by
  obtain ⟨y,hit⟩ := h
  rw [PC.System.queryHit,square_powerHit] at hit
  exact ⟨_,_,squareEquiv_output r c B z.2.1,squareEquiv_input r c B z.2.2,y,hit⟩

end Rigidity.E3.Poly
