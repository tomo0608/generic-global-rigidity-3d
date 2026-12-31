module

public import Rigidity.FiniteExtrema
public import Rigidity.Packing

@[expose] public section

open Function Matrix SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ} {x : Config n d}

theorem minimal_rigid_rows (h : InfRigid G p x) :
    ∃ H : Graph n, H ≤ G ∧ InfRigid H p x ∧ IndependentAt H p x := by
  let S := {H : Graph n | H ≤ G ∧ InfRigid H p x}
  obtain ⟨H,⟨le,hr⟩,hmin⟩ := Rigidity.minimal_in S
    (Set.toFinite _) ⟨G,le_rfl,h⟩
  refine ⟨H,le,hr,?_⟩
  have single (e : Edge H) : ∃ w : Config n d, ∀ f : Edge H,
      rate (weights H p x) w f = if f = e then 1 else 0 := by
    let D := H.deleteEdges {s(src e,dst e)}
    have nd : ¬ InfRigid D p x := by
      intro hd
      have eq : H = D := hmin D ⟨(deleteEdges_le (G := H) {s(src e,dst e)}).trans le, hd⟩ (deleteEdges_le (G := H) {s(src e,dst e)})
      have hh : H.Adj (src e) (dst e) := e.property.2
      have hd' : D.Adj (src e) (dst e) := eq ▸ hh
      exact (deleteEdges_adj.mp hd').2 rfl
    unfold InfRigid at nd
    push_neg at nd
    obtain ⟨u,hu,a,b,hab⟩ := nd
    have rest (f : Edge H) (hne : f ≠ e) : rate (weights H p x) u f = 0 :=
      hu ⟨f.val,f.property.1,deleteEdges_adj.mpr ⟨f.property.2,
        fun he => hne (edge_inj he)⟩⟩
    have nz : rate (weights H p x) u e ≠ 0 := by
      intro hz
      apply hab
      apply hr u _ a b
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

theorem packs_of_full {g : Slot G d → ℝ} [Nonempty (Fin n)]
    (hk : Kills g) (hr : FullRows g) : Packs G d := by
  obtain ⟨W,hw⟩ := hr
  let B := fun (e : Edge G) (k : Fin d) (f : Edge G) => g (e,k) * diff (W f) (e,k)
  let L := (Matrix.detRowAlternating (n := Edge G) (R := ℝ)).toMultilinearMap
  have eq : test W g = Matrix.of (fun e => ∑ k, B e k) := by
    ext e f
    simp only [Matrix.of_apply, Finset.sum_apply, B, test, rate]
  have ht := hw
  rw [eq] at ht
  change L (fun e => ∑ k, B e k) ≠ 0 at ht
  rw [L.map_sum (α := fun _ => Fin d) B] at ht
  obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  let z : Slot G d → ℝ := fun i => if i.2 = c i.1 then g i else 0
  have ev (u : Config n d) (e : Edge G) :
      rate z u e = g (e,c e) * diff u (e,c e) := by
    simp [rate,z,ite_mul]
  have eq' : test W z = Matrix.of (fun e => B e (c e)) := by
    ext i j
    exact ev (W j) i
  have hd : (test W z).det ≠ 0 := by rw [eq']; exact hc
  have kill := kills_transfer hk hw hd
  have conn (k : Fin d) : (piece c k).Connected := by
    constructor
    intro a b
    let u : Config n d := fun i j => if j = k ∧ (piece c k).Reachable a i then 1 else 0
    have zero (e : Edge G) : rate z u e = 0 := by
      rw [ev]
      by_cases he : c e = k
      · have adj : (piece c k).Adj (src e) (dst e) := ⟨e,he,rfl⟩
        have same : (piece c k).Reachable a (src e) ↔ (piece c k).Reachable a (dst e) :=
          ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
        simp [u,diff,he,same]
      · simp [u,diff,he]
    by_contra hn
    have h := congrFun (kill u zero a b) k
    simp [u,hn,Reachable.refl] at h
  choose T tsub tree using fun k => (conn k).exists_isTree_le
  refine ⟨T, fun k => ⟨?_,tree k⟩, ?_⟩
  · intro a b hab
    obtain ⟨e,_,ef⟩ := tsub k hab
    have he : G.Adj (src e) (dst e) := e.property.2
    rcases Sym2.eq_iff.mp ef with h'|h' <;> rw [h'.1,h'.2] at he
    · exact he
    · exact he.symm
  · intro i j ne a b hi hj
    obtain ⟨e,hei,he⟩ := tsub i hi
    obtain ⟨f,hfj,hf⟩ := tsub j hj
    exact ne (hei.symm.trans ((congrArg c (edge_inj (he.trans hf.symm))).trans hfj))

theorem InfRigid.packs [Nonempty (Fin n)] (hr : InfRigid G p x) : Packs G d := by
  obtain ⟨H,le,hi,hw⟩ := minimal_rigid_rows hr
  obtain ⟨T,hT,dis⟩ := packs_of_full (g := weights H p x) hi hw
  exact ⟨T,fun k => ⟨(hT k).1.trans le,(hT k).2⟩,dis⟩

theorem nonintegral_infinitesimal [Nonempty (Fin n)] (hp : ∀ z : ℤ, p ≠ (z : ℝ)) :
    (∃ x : Config n d, InfRigid G p x) ↔ Packs G d :=
  ⟨fun ⟨_,h⟩ => h.packs, fun ht => (dense_infRigid hp ht).nonempty⟩

end Rigidity
