import Rigidity.Euclidean3.Complexity.Matrices.PolyElimTime
import Rigidity.Euclidean3.Complexity.Matrices.Elimination
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


open PC.Elimination

/-- Each successful test removes one rank unit. After the matrix
vanishes, the encoded state is stationary, including on empty inputs. -/
theorem elimTrace (A : Matrix (Fin r) (Fin c) ℚ)
    (P : Matrix (Fin r) (Fin c) ℚ → ℕ → Prop) (init : P A 0)
    (next : ∀ B k, P B k → ∀ i j, B i j ≠ 0 → P (update B i j) (k+1)) (n : ℕ) :
    ∃ k B, elimStep^[n] (tally 0 A) = tally k B ∧ P B k ∧
      k ≤ n ∧ k + B.rank = A.rank ∧ (k = n ∨ B = 0) := by
  induction n with
  | zero => exact ⟨0,A,rfl,init,le_rfl,zero_add _,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,B,e,p,le,rk,stop⟩ := ih
    rw [Function.iterate_succ_apply',e]
    by_cases h : B = 0
    · subst B
      exact ⟨k,0,elimStep_zero _,p,by omega,rk,Or.inr rfl⟩
    obtain ⟨i,j,hi,hj,nz⟩ := pivot_exists_fin h
    have dec := rank_update B i j nz
    exact ⟨k+1,update B i j,elimStep_update B k i j hi hj nz,next _ _ p i j nz,
      by omega,by omega,Or.inl (congrArg Nat.succ (stop.resolve_right h))⟩

theorem elimRank_correct (A : Matrix (Fin r) (Fin c) ℚ) :
    elimRank (encodeFinMatrix A) = unary A.rank := by
  obtain ⟨k,B,e,_,_,rk,stop⟩ :=
    elimTrace A (fun _ _ => True) trivial (by intros; trivial) (encodeFinMatrix A).length
  have le := A.rank_le_card_width
  rw [Fintype.card_fin] at le
  have hc : c ≤ (encodeFinMatrix A).length := by
    simpa [encodeFinMatrix] using cols_le (encodeFinMatrix A)
  have eq : k = A.rank := by
    rcases stop with s|s
    · omega
    subst B
    simpa using rk
  rw [elimRank,startRank_fin,e,tally,left_join,eq]

end Rigidity.E3.Poly
