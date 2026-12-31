module

public import Rigidity.Nonintegral

@[expose] public section

noncomputable section
open Function Matrix Finset SimpleGraph
open scoped Classical
namespace Rigidity
variable {n d : ℕ} {G : Graph n}

def Kills (g : Slot G d → ℝ) : Prop :=
  ∀ u, (∀ e, rate g u e = 0) → ∀ a b, u a = u b

theorem same_rates {g : Slot G d → ℝ} (kill : Kills g)
    (u v : Config n d) (h : rate g u = rate g v) (e : Edge G) (k : Fin d) :
    diff u (e,k) = diff v (e,k) := by
  have z : ∀ f, rate g (u-v) f = 0 := by
    intro f
    have hh := congrFun h f
    rw [← sub_eq_zero] at hh
    unfold rate at *
    rw [← Finset.sum_sub_distrib] at hh
    rw [← hh]
    apply sum_congr rfl
    intro i _
    simp only [diff, Pi.sub_apply]
    ring
  have eq := congrFun (kill _ z (src e) (dst e)) k
  simp only [Pi.sub_apply] at eq
  unfold diff
  dsimp
  linarith

theorem kills_transfer {g h : Slot G d → ℝ} (kill : Kills g)
    {W : Edge G → Config n d} (hg : (test W g).det ≠ 0) (hh : (test W h).det ≠ 0) :
    Kills h := by
  intro u hu
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((test W g).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hg))
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((test W h).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hh))
  obtain ⟨v,hv⟩ := surj (rate g u)
  let w : Config n d := fun i k => ∑ f, W f i k * v f
  have eval (z : Slot G d → ℝ) : (test W z).mulVec v = rate z w := by
    funext e
    simp only [Matrix.mulVec, dotProduct, test, Matrix.of_apply, rate, diff, w,
      ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [eval] at hv
  have vz : v = 0 := by
    apply inj
    rw [eval, Matrix.mulVec_zero]
    funext e
    simp only [rate, same_rates kill w u hv]
    exact hu e
  apply kill
  intro e
  rw [← hv]
  simp [rate, w, vz, diff]

theorem full_identity {W : Edge G → Config n d} {g : Slot G d → ℝ} (h : test W g = 1) : FullRows g :=
  ⟨W,by rw [h,det_one]; exact one_ne_zero⟩

theorem tree_weights (h : Packs G d) :
    ∃ H : Graph n, H ≤ G ∧ ∃ g : Slot H d → ℝ, FullRows g ∧ Kills g := by
  obtain ⟨T,hT,hd⟩ := h
  let H : Graph n := {
    Adj := fun a b => ∃ k, (T k).Adj a b
    symm := by constructor; rintro a b ⟨k,hk⟩; exact ⟨k,hk.symm⟩
    loopless := by constructor; rintro a ⟨k,hk⟩; exact hk.ne rfl }
  have le : H ≤ G := by
    rintro i j ⟨k,hk⟩
    exact (hT k).1 hk
  let g : Slot H d → ℝ := fun i => if (T i.2).Adj (src i.1) (dst i.1) then 1 else 0
  have calcRate (e : Edge H) (k : Fin d) (he : (T k).Adj (src e) (dst e))
      (u : Config n d) : rate g u e = diff u (e,k) := by
    unfold rate
    rw [Finset.sum_eq_single k]
    · simp [g,he]
    · intro i _ ine
      simp [g,hd k i ine.symm _ _ he]
    · simp
  refine ⟨H, le, g, ?_, ?_⟩
  · choose c hc using fun e : Edge H => (show ∃ k, (T k).Adj (src e) (dst e) from e.property.2)
    let D (e : Edge H) := (T (c e)).deleteEdges {s(src e,dst e)}
    let W : Edge H → Config n d := fun e i k =>
      if k = c e ∧ (D e).Reachable (src e) i then 1 else 0
    have mat : test W g = 1 := by
      ext e f
      change rate g (W f) e = _
      rw [calcRate e _ (hc e), Matrix.one_apply]
      by_cases eq : e = f
      · subst f
        have hn : ¬ (D e).Reachable (src e) (dst e) :=
          (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp
            (hT _).2.isAcyclic (hc e)))
        simp [diff,W,hn,Reachable.refl]
      · by_cases ec : c e = c f
        · have adj : (D f).Adj (src e) (dst e) :=
            deleteEdges_adj.mpr ⟨ec ▸ hc e, fun hh => eq (edge_inj hh)⟩
          have same : (D f).Reachable (src f) (src e) ↔ (D f).Reachable (src f) (dst e) :=
            ⟨fun a => a.trans adj.reachable, fun a => a.trans adj.symm.reachable⟩
          simp [eq,ec,diff,W,same]
        · simp [eq,ec,diff,W]
    exact full_identity mat
  · intro u hu a b
    funext k
    apply constant_of_reachable (f := fun i => u i k) ((hT k).2.connected.preconnected a b)
    intro i j hij
    rcases lt_or_gt_of_ne hij.ne with lt|gt
    · let e : Edge H := ⟨(i,j),lt,⟨k,hij⟩⟩
      exact sub_eq_zero.mp ((calcRate e k hij u).symm.trans (hu e))
    · let e : Edge H := ⟨(j,i),gt,⟨k,hij.symm⟩⟩
      exact (sub_eq_zero.mp ((calcRate e k hij.symm u).symm.trans (hu e))).symm

theorem InfRigid.mono {p : ℝ} {x : Config n d} {H : Graph n} (hi : InfRigid H p x)
    (le : H ≤ G) : InfRigid G p x := by
  intro u hu
  exact hi u fun e => hu ⟨e.val,e.property.1,le e.property.2⟩

theorem dense_infRigid {p : ℝ} (hp : ∀ z : ℤ, p ≠ (z : ℝ)) (ht : Packs G d) :
    Dense {x : Config n d | InfRigid G p x} := by
  obtain ⟨H,le,g,⟨W,hW⟩,kill⟩ := tree_weights ht
  apply (dense_specialization (test_multi W) hp hW).mono
  intro x hx
  exact InfRigid.mono (H := H) (kills_transfer kill hW hx) le

end Rigidity
