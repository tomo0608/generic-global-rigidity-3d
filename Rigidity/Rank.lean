module

public import Rigidity.FiniteExtrema
public import Rigidity.GenericRank

@[expose] public section

open Function Matrix SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ} {x : Config n d}


theorem rate_add (G : Graph n) (p : ℝ) (x : Config n d) :
    ∀ a b, rate (weights G p x) (a + b) = rate (weights G p x) a + rate (weights G p x) b := by
  intro a b
  funext e
  exact (Finset.sum_congr rfl fun k _ =>
    (congrArg (fun z => weights G p x (e,k) * z)
      (add_sub_add_comm (a (src e) k) (b (src e) k) (a (dst e) k) (b (dst e) k))).trans
      (mul_add _ _ _)).trans Finset.sum_add_distrib

theorem rate_smul (G : Graph n) (p : ℝ) (x : Config n d) :
    ∀ (c : ℝ) a, rate (weights G p x) (c • a) = c • rate (weights G p x) a := by
  intro c a
  funext e
  exact (Finset.sum_congr rfl fun k _ =>
    (congrArg (fun z => weights G p x (e,k) * z)
      (mul_sub c (a (src e) k) (a (dst e) k)).symm).trans
      (mul_left_comm _ _ _)).trans (Finset.mul_sum _ _ _).symm

def rowMap (G : Graph n) (p : ℝ) (x : Config n d) :
    Config n d →ₗ[ℝ] (Edge G → ℝ) where
  toFun := rate (weights G p x)
  map_add' := rate_add G p x
  map_smul' := rate_smul G p x

def rowRank (G : Graph n) (p : ℝ) (x : Config n d) :=
  Module.finrank ℝ (LinearMap.range (rowMap G p x))

def Spans (H G : Graph n) (p : ℝ) (x : Config n d) :=
  ∀ u, (∀ e, rate (weights H p x) u e = 0) → ∀ f, rate (weights G p x) u f = 0

theorem basis_rows (G : Graph n) (p : ℝ) (x : Config n d) :
    ∃ H : Graph n, H ≤ G ∧ Spans H G p x ∧ IndependentAt H p x := by
  let S := {H : Graph n | H ≤ G ∧ Spans H G p x}
  obtain ⟨H,⟨le,hr⟩,hmin⟩ := Rigidity.minimal_in S
    (Set.toFinite _) ⟨G,le_rfl,fun _ h => h⟩
  refine ⟨H,le,hr,?_⟩
  have single (e : Edge H) : ∃ w : Config n d, ∀ f : Edge H,
      rate (weights H p x) w f = if f = e then 1 else 0 := by
    let D := H.deleteEdges {s(src e,dst e)}
    have nd : ¬ Spans D G p x := by
      intro hd
      have eq : H = D := hmin D ⟨(deleteEdges_le (G := H) {s(src e,dst e)}).trans le, hd⟩ (deleteEdges_le (G := H) {s(src e,dst e)})
      have hh : H.Adj (src e) (dst e) := e.property.2
      have hd' : D.Adj (src e) (dst e) := eq ▸ hh
      exact (deleteEdges_adj.mp hd').2 rfl
    unfold Spans at nd
    push_neg at nd
    obtain ⟨u,hu,a,hab⟩ := nd
    have rest (f : Edge H) (hne : f ≠ e) : rate (weights H p x) u f = 0 :=
      hu ⟨f.val,f.property.1,deleteEdges_adj.mpr ⟨f.property.2,
        fun he => hne (edge_inj he)⟩⟩
    have nz : rate (weights H p x) u e ≠ 0 := by
      intro hz
      apply hab
      apply hr u _ a
      intro f
      by_cases hfe : f = e
      · rwa [hfe]
      · exact rest f hfe
    let z := rate (weights H p x) u e
    refine ⟨fun i k => u i k / z, ?_⟩
    intro f
    have sc : rate (weights H p x) (fun i k => u i k / z) f =
        rate (weights H p x) u f / z := by
      simp only [rate,diff, ← sub_div, ← mul_div_assoc, Finset.sum_div]
    rw [sc]
    by_cases eq : f = e
    · subst f
      exact (div_self nz).trans (if_pos rfl).symm
    · rw [rest f eq,zero_div,if_neg eq]
  choose W hw using single
  apply full_identity (W := W)
  ext e f
  exact (hw f e).trans Matrix.one_apply.symm

theorem rank_mono_spans {H : Graph n} (h : Spans H G p x) :
    rowRank G p x ≤ rowRank H p x := by
  have le : LinearMap.ker (rowMap H p x) ≤ LinearMap.ker (rowMap G p x) := by
    intro u hu
    exact LinearMap.mem_ker.mpr (funext (h u (congrFun (LinearMap.mem_ker.mp hu))))
  have hk := Submodule.finrank_mono le
  have a := (rowMap G p x).finrank_range_add_finrank_ker
  have b := (rowMap H p x).finrank_range_add_finrank_ker
  unfold rowRank
  omega

theorem rank_mono {H : Graph n} (le : H ≤ G) : rowRank H p x ≤ rowRank G p x :=
  rank_mono_spans fun _ hu f => hu ⟨f.val,f.property.1,le f.property.2⟩

theorem rank_independent (h : IndependentAt G p x) :
    rowRank G p x = Fintype.card (Edge G) := by
  have surj : Surjective (rowMap G p x) := fullRows_iff_surjective.mp h
  unfold rowRank
  rw [LinearMap.range_eq_top.mpr surj]
  simp

theorem rank_forests (G : Graph n) (hp : 1 < p) (hs : ∀ z : ℤ, p ≠ (z : ℝ))
    (hx : PGeneric p x) :
    IsGreatest {r : ℕ | ∃ H : Graph n, H ≤ G ∧ Forests H d ∧ Fintype.card (Edge H) = r}
      (rowRank G p x) := by
  obtain ⟨H,le,spanH,ind⟩ := basis_rows G p x
  refine ⟨⟨H,le,necessary_forests ind,?_⟩,?_⟩
  · exact (rank_independent ind).symm.trans (le_antisymm (rank_mono le) (rank_mono_spans spanH))
  · rintro r ⟨K,sub,hf,rfl⟩
    rw [← rank_independent ((generic_independent_nonint hp hs hx).mpr hf)]
    exact rank_mono sub

end Rigidity
