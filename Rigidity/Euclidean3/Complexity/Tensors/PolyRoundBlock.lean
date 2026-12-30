import Rigidity.Euclidean3.Complexity.Programs.PolySweep
open Polynomial
namespace Rigidity.E3.Poly
variable {m r c : ℕ} {u : Args m → Word}


/-- The three-parameter search followed by a row-major sweep. -/
def roundTables (r c a d : ℕ) (B : Table) (A M : Tables) : Tables :=
  cutTables a d d (sweepTables r c a d B A (selectTables r c a d B A M) (a*(d*d)))

theorem computes_roundTables {B : Args m → Table} {A M : Args m → Tables}
    {r' c' a d : Args m → ℕ} (hr : ComputesNat r') (hc : ComputesNat c')
    (ha : ComputesNat a) (hd : ComputesNat d)
    (hb : ComputesTable B) (hA : ComputesTables A) (hM : ComputesTables M) :
    ComputesTables (fun x => roundTables (r' x) (c' x) (a x) (d x) (B x) (A x) (M x)) :=
  computes_sweepTables hr hc ha hd hb hA (computes_selectTables hr hc ha hd hb hA hM)
    (ha.mul (hd.mul hd))

variable {a d : ℕ} {B : Table} {A M : Tables}

theorem roundTables_bound (l i j : ℕ) :
    ∃ z : ℕ, z ≤ c*d ∧ roundTables r c a d B A M l i j = z := by
  unfold roundTables cutTables
  split
  · next h =>
      have hlt := (serialEquiv a d (⟨l,h.1⟩,⟨i,h.2.1⟩,⟨j,h.2.2⟩)).isLt
      rw [serialEquiv_val] at hlt
      exact (sweepTables_value _ _ _ _).resolve_left fun e => not_le.mpr hlt e.1
  exact ⟨0,Nat.zero_le _,by simp⟩

theorem roundTables_spec (hd : 0 < d) :
    ∃ t, tableScore r c a d B A M ≤ d*t ∧
      d*t ≤ tableScore r c a d B A (roundTables r c a d B A M) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let b := toMatrix r c B
  let p := matTables a r c A
  let q := matTables a d d M
  obtain ⟨t,lo,hi⟩ := PC.rationalSelect_spec b p q
  have e : tableScore r c a d B A (selectTables r c a d B A M) =
      (PC.blow b p (PC.rationalSelect b p q)).rank :=
    tableScore_eq b p _ (fun _ _ => rfl) (fun _ _ _ => rfl)
      (selectTables_eq b p q (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl))
  rw [← e] at hi
  refine ⟨t,?_,(hi.trans (sweepTables_rank _ le_rfl)).trans_eq ?_⟩
  · rwa [tableScore_eq b p q (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  apply tableScore_congr
  intro l i j
  simp only [roundTables,cutTables,if_pos (And.intro l.isLt (And.intro i.isLt j.isLt))]

end Rigidity.E3.Poly
