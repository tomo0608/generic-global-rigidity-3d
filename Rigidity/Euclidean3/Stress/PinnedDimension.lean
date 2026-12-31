module

public import Rigidity.Euclidean3.Stress.RegularFiber

@[expose] public section

noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3.GHT
variable {n : ℕ} {G : Graph n} {V : Finset (Fin n)} {p q : Config n 3}
  {M : StressMatrix n} {o : Fin n} {S A : Slots G V}


open Module
lemma extra_dim (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (U : Finset (Fin n)) :
    finrank ℝ (E × Point 3 × (↥(Uᶜ) → Point 3)) = finrank ℝ E + (3 + (n - U.card) * 3) := by
  rw [finrank_prod,finrank_prod]
  simp [Point,finrank_pi_fintype,card_compl]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
lemma upper (hp : AlgebraicGeneric p) (r : Rigid G V) (M : StressMatrix n)
    (ho : o ∈ V) : finrank ℝ (LinearMap.ker (derivative G V M o (pinAt V o p))) ≤ 3 := by
  let K := LinearMap.ker (derivative G V M o (pinAt V o p))
  let f : (K × Point 3 × (↥(Vᶜ) → Point 3)) →ₗ[ℝ] Config n 3 := {
    toFun x i := if h : i ∈ V then x.1.val.val i + x.2.1 else x.2.2 ⟨i,mem_compl.mpr h⟩
    map_add' := by
      intro x y
      funext i
      by_cases m : i ∈ V <;> simp [m,add_add_add_comm]
    map_smul' := by
      intro t x
      funext i
      by_cases m : i ∈ V <;> simp [m,smul_add] }
  have inj : Function.Injective f := by
    intro x y e
    have b : x.2.1 = y.2.1 := by
      simpa [f,ho,x.1.val.property.2.1,y.1.val.property.2.1] using congrFun e o
    refine Prod.ext (Subtype.ext (Subtype.ext (funext fun i => ?_))) (Prod.ext b ?_)
    · by_cases m : i ∈ V
      · simpa [f,m,b] using congrFun e i
      rw [x.1.val.property.2.2 _ m,y.1.val.property.2.2 _ m]
    funext i
    simpa [f,mem_compl.mp i.property] using congrFun e i.val
  have sub : LinearMap.range f ≤ LinearMap.ker (rowMap (restrict G V) 2 p) := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    have k : rowMap (restrict G V) 2 (pinAt V o p) x.1.val.val e = 0 :=
      congrFun (LinearMap.mem_ker.mp x.1.property) e
    rw [eval_row,vel,pin_diff o e.property.2.1 e.property.2.2.1] at k
    rw [eval_row,vel]
    simpa [f,e.property.2.1,e.property.2.2.1] using k
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at le
  have eq := (rowMap (restrict G V) 2 p).finrank_range_add_finrank_ker
  rw [extra_dim K V] at le
  have rank := r.2
  rw [rank_at_generic hp,rowRank] at rank
  simp only [Point,Config,finrank_prod,finrank_pi_fintype,finrank_pi,finrank_self,Fintype.card_coe,Fintype.card_fin,card_compl,Finset.sum_const,card_univ,smul_eq_mul] at eq
  have a := r.1
  have m := card_le_univ V
  rw [Fintype.card_fin] at m
  change finrank ℝ K ≤ 3
  rw [rank,mul_one] at eq
  have le2 : finrank ℝ K + (3 + (n - V.card) * 3) + (3 * V.card - 6) ≤ n * 3 :=
    (Nat.add_le_add_right le _).trans (le_of_eq ((Nat.add_comm _ _).trans eq))
  omega

lemma pinned_span (hp : AlgebraicGeneric p) (size : 4 ≤ V.card) (o : Fin n) :
    FullSpan V (pinAt V o p) := by
  intro u c h
  apply full_span hp size u (c + p o ⬝ᵥ u)
  intro i hi
  have z := h i hi
  rw [pinAt,if_pos hi,sub_dotProduct] at z
  exact sub_eq_iff_eq_add.mp z

end Rigidity.E3.GHT
