module

public import Rigidity.MinRank

@[expose] public section

open Function
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ} {x : Config n d}

def Tight (G : Graph n) (d : ℕ) := Sparse G d ∧ ec G = (n-1)*d

lemma rigid_rank [Nonempty (Fin n)] :
    InfRigid G p x ↔ rowRank G p x = (n-1)*d := by
  let o : Fin n := Classical.arbitrary _
  let K := LinearMap.ker (rowMap G p x)
  let L : Point d →ₗ[ℝ] K := {
    toFun := fun a => ⟨fun _ => a,by
      apply LinearMap.mem_ker.mpr
      funext e
      change rate (weights G p x) (fun _ => a) e = 0
      simp [rate,diff]⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Injective L := fun _ _ h => congrFun (congrArg Subtype.val h) o
  have dim := L.finrank_range_of_inj inj
  have r := (rowMap G p x).finrank_range_add_finrank_ker
  simp only [Config,Point,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at dim r
  have nd : d ≤ n*d := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt o.isLt)
  unfold rowRank
  rw [Nat.sub_mul,one_mul]
  constructor
  · intro h
    have sur : Surjective L := by
      intro u
      refine ⟨u.val o,Subtype.ext (funext fun i => ?_)⟩
      exact h u.val (congrFun (LinearMap.mem_ker.mp u.property)) o i
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at dim
    unfold K at dim
    omega
  · intro he u hu a b
    have eq : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ K := by
      rw [dim]
      unfold K
      rw [he] at r
      have tmp := Nat.sub_add_cancel nd
      exact Nat.add_left_cancel (tmp.trans r.symm)
    have sur := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)
    obtain ⟨v,hv⟩ := sur ⟨u,LinearMap.mem_ker.mpr (funext hu)⟩
    have e : (fun _ : Fin n => v) = u := congrArg Subtype.val hv
    rw [← e]

lemma independent_rank : IndependentAt G p x ↔ rowRank G p x = ec G := by
  refine ⟨rank_independent,fun h => fullRows_iff_surjective.mpr ?_⟩
  change Surjective (rowMap G p x)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact h

theorem minimal_regular [Nonempty (Fin n)] (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hx : MaxRank G p x) :
    Local G p x ∧ IndependentAt G p x ↔ Tight G d := by
  rw [(regular_noninteger hp hs hx).1,rigid_rank]
  constructor
  · rintro ⟨r,ind⟩
    exact ⟨(necessary_forests ind).sparse,(rank_independent ind).symm.trans r⟩
  · rintro ⟨s,c⟩
    obtain ⟨y,hy⟩ := (nonintegral_independence hs).mpr (sparse_iff_forests.mp s)
    have lower := hx y
    rw [rank_independent hy] at lower
    have upper := (LinearMap.range (rowMap G p x)).finrank_le
    rw [Module.finrank_pi] at upper
    have e := le_antisymm (show rowRank G p x ≤ ec G from upper) lower
    exact ⟨e.trans c,independent_rank.mpr e⟩
end Rigidity
