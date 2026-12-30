import Rigidity.Euclidean3.Complexity.Matrices.PolyInverseStep

/-! The leading square loses one rank unit at every nonstationary
step. The entire augmented matrix follows the same elimination orbit,
so its entries satisfy the determinantal height bound. -/
open Polynomial
namespace Rigidity.E3.Poly
namespace Inverse
open PC.Elimination
variable {m n : ℕ}

theorem trace (A : Square (n+n)) (P : Square (n+n) → Prop) (init : P A)
    (next : ∀ B, P B → ∀ i j : Fin n, corner B i j ≠ 0 →
      P (update B (Fin.castAdd n i) (Fin.castAdd n j))) (t : ℕ) :
    ∃ k B, (step n)^[t] (encodeFinMatrix A) = encodeFinMatrix B ∧
      Invariant A B k ∧ P B ∧ k + (corner B).rank = (corner A).rank ∧
      (k = t ∨ corner B = 0) := by
  induction t with
  | zero => exact ⟨0,A,rfl,Invariant.start _,init,zero_add _,Or.inl rfl⟩
  | succ t ih =>
    obtain ⟨k,B,eq,inv,hp,rk,stop⟩ := ih
    rw [Function.iterate_succ_apply',eq]
    by_cases h : corner B = 0
    · exact ⟨k,B,step_stop B h,inv,hp,rk,Or.inr h⟩
    obtain ⟨i,j,hi,hj,nz⟩ := pivot_exists_fin h
    refine ⟨k+1,_,step_update B i j hi hj nz,inv.step _ _ nz,next B hp i j nz,?_,
      Or.inl (congrArg Nat.succ (stop.resolve_right h))⟩
    rw [corner_update]
    have := rank_update (corner B) i j nz
    omega

theorem trace_end (A : Square (n+n)) (P : Square (n+n) → Prop) (init : P A)
    (next : ∀ B, P B → ∀ i j : Fin n, corner B i j ≠ 0 →
      P (update B (Fin.castAdd n i) (Fin.castAdd n j))) :
    ∃ B, (step n)^[n] (encodeFinMatrix A) = encodeFinMatrix B ∧ P B ∧ corner B = 0 := by
  obtain ⟨k,B,eq,_,hp,rk,stop⟩ := trace A P init next n
  refine ⟨B,eq,hp,?_⟩
  by_contra h
  have kt := stop.resolve_right h
  have size := (corner A).rank_le_card_width
  rw [Fintype.card_fin] at size
  obtain ⟨i,j,_,_,nz⟩ := pivot_exists_fin h
  have := rank_update (corner B) i j nz
  omega

theorem length_le (A : Square (n+n)) (t : ℕ) :
    ((step n)^[t] (encodeFinMatrix A)).length ≤ elimBound.eval (encodeFinMatrix A).length := by
  obtain ⟨k,B,e,inv,_,_,_⟩ := trace A (fun _ => True) trivial (by intros; trivial) t
  rw [e]
  let l := (encodeFinMatrix A).length
  have sz : n+n ≤ l := by simpa [encodeFinMatrix,l] using cols_le (encodeFinMatrix A)
  have len : ∀ i j, ratHeight (A i j) ≤ l+1 := by
    intro i j
    apply Nat.le_succ_of_le
    simpa [l,encodeFinMatrix] using encoded_height_le (ofMatrix A) i.isLt j.isLt
  have rk := A.rank_le_card_width
  rw [Fintype.card_fin] at rk
  have b := tally_bound B (Nat.zero_le l) sz sz
    (inv.height_le len (rk.trans (Nat.le_succ_of_le sz)))
  rw [tally,join_length] at b
  exact (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans b)

end Inverse
end Rigidity.E3.Poly
