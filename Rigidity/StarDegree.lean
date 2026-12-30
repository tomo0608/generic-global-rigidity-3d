import Rigidity.StarSystem
open Function Module Finset
noncomputable section
namespace Rigidity.Star.Network
variable {n : ℕ} {E : Type} (N : Network n E)
def Supported (S : Finset (Fin n)) := ∀ e, N.left e ∈ S ∧ N.right e ∈ S

theorem sparse [Fintype E] {S : Finset (Fin n)} (hs : N.Supported S)
    (hn : S.Nonempty) {g : E → Point 3} (h : Surjective (N.equation g)) :
    Fintype.card E ≤ (S.card-1)*3 := by
  obtain ⟨o,ho⟩ := hn
  let A := S.erase o
  let lift : (↥A → Point 3) →ₗ[ℝ] Config n 3 := {
    toFun := fun u i => if hi : i ∈ A then u ⟨i,hi⟩ else 0
    map_add' := by intro u v; funext i; by_cases hi : i ∈ A <;> simp [hi]
    map_smul' := by intro c u; funext i; by_cases hi : i ∈ A <;> simp [hi] }
  let L := (N.equation g).comp lift
  have sur : Surjective L := by
    intro r
    obtain ⟨u,rfl⟩ := h r
    let w : ↥A → Point 3 := fun i => u i.val - u o
    have hw (i : Fin n) (hi : i ∈ S) : lift w i = u i - u o := by
      by_cases he : i = o
      · subst i; simp [lift,A]
      · simp [lift,A,hi,he,w]
    refine ⟨w,?_⟩
    funext e
    change edgeRate (g e) (lift w (N.left e) - lift w (N.right e)) =
      edgeRate (g e) (u (N.left e) - u (N.right e))
    rw [hw _ (hs e).1,hw _ (hs e).2,sub_sub_sub_cancel_right]
  have le := L.finrank_range_le
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi] at le
  simpa [A,Point,finrank_pi_fintype,card_erase_of_mem ho] using le

open scoped Classical in
theorem low [Fintype E] {S : Finset (Fin n)} (hs : N.Supported S)
    (hn : S.Nonempty) {g : E → Point 3} (h : Surjective (N.equation g)) :
    ∃ v ∈ S, Fintype.card (N.Fan v) ≤ 5 := by
  have total : ∑ v ∈ S, Fintype.card (N.Fan v) = Fintype.card E * 2 := by
    have deg (v) : Fintype.card (N.Fan v) =
        ∑ e : E, if N.incident v e then 1 else 0 := by
      simp [Fan,Fintype.card_subtype]
    simp_rw [deg]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : E, (2 : ℕ) := by
        apply sum_congr rfl
        intro e _
        have eq (v) : (if N.incident v e then 1 else 0 : ℕ) =
            (if N.left e = v then 1 else 0) + (if N.right e = v then 1 else 0) := by
          unfold incident
          by_cases hl : N.left e = v
          · have hr : N.right e ≠ v := fun h => N.distinct e (hl.trans h.symm)
            simp [hl,hr]
          · simp [hl]
        simp_rw [eq]
        simp [sum_add_distrib,(hs e).1,(hs e).2]
      _ = _ := by simp
  have le := N.sparse hs hn h
  have pos := card_pos.mpr hn
  by_contra! bad
  have big := sum_le_sum (s := S) (f := fun _ => 6) (g := fun v => Fintype.card (N.Fan v))
    (fun v hv => bad v hv)
  rw [total,sum_const,smul_eq_mul] at big
  omega
end Rigidity.Star.Network
