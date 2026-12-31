module

public import Rigidity.Euclidean3.LocalRigidity.BadMotions.BadPinned

@[expose] public section

/-! A low-degree pinned vertex would admit a replacement triangle in
its deletion. This finishes the degree bound of JT Lemma 5.9. -/
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Bad
open FiveProof
variable {n : ℕ} {G H : Graph n} {S V B D : Finset (Fin n)} {p q r : Config n 4}
  {v i j w a b : Fin n} {A : Mat4}

lemma Minimal.pinned_degree (hp : AlgebraicGeneric p) (c : Minimal G V S p)
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (ds : D ⊆ S) (dc : D.card = 3) (ad : a ∉ D) (bd : b ∉ D) (hv : v ∈ D)
    (m : Motion (restrict G V) p q) (pq : Pinned D q) (act : q a ≠ 0)
    {ρ : ℝ} (nz : ρ ≠ 0) (ratio : q b = ρ • q a) :
    4 ≤ (nbr G V v).card := by
  by_contra! small
  have av : a ≠ v := fun e => ad (e ▸ hv)
  have bv : b ≠ v := fun e => bd (e ▸ hv)
  have va := c.sub ha
  have vb := c.sub hb
  have vv := c.sub (ds hv)
  have aq : p b ⬝ᵥ q a = 0 := (pinned_ab m nz ratio).1
  have nt : ¬ TrivialOn S p q := by
    rintro ⟨K,sk,f⟩
    exact act ((f a ha).trans (skew_pinned sk hp dc
      (fun i hi => (f _ (ds hi)).symm.trans (pq _ hi)) _))
  let T := D.erase v
  have ts : T ⊆ D := erase_subset _ _
  have tc : T.card = 2 := by rw [show T = D.erase v from rfl,card_erase_of_mem hv,dc]
  have at' : a ∉ T := fun h => ad (ts h)
  have bt : b ∉ T := fun h => bd (ts h)
  have scale (r) (mr : Motion (restrict G V) p r) (pr : Pinned T r) (cr : p b ⬝ᵥ r a = 0) :
      ∃ t : ℝ, ∀ i ∈ V, r i = t • q i := by
    obtain ⟨t,K,sk,f⟩ := c.unimotion hp m nt mr
    have pinK (i) (hi : i ∈ T) : K *ᵥ p i = 0 := by
      rw [← f i (c.sub (ds (ts hi))),Pi.sub_apply,Pi.smul_apply,pq i (ts hi),pr i hi,smul_zero,sub_zero]
    have cross : p b ⬝ᵥ K *ᵥ p a = 0 := by
      rw [← f a va,Pi.sub_apply,Pi.smul_apply,dotProduct_sub,dotProduct_smul,cr,aq,smul_zero,sub_zero]
    have z := two_pins hp tc at' bt ne sk pinK cross
    exact ⟨t,fun i hi => sub_eq_zero.mp ((f _ hi).trans (z i))⟩
  obtain ⟨w,hw,wd⟩ : ∃ w ∈ nbr G V v, w ∉ D := by
    by_contra! sub
    obtain ⟨x,nx,perp⟩ := perp_three hp dc ad
    have zero : Motion (restrict G (V.erase v)) p 0 := by
      exact ⟨fun _ => by simp,fun _ _ _ => by simp [sigma]⟩
    have aux := update_motion zero x (perp _ hv) (by
      intro i hi
      simp [perp _ (sub i hi)])
    obtain ⟨t,f⟩ := scale _ aux (fun i hi => by simp [(mem_erase.mp hi).1]) (by simp [av])
    exact nx (by simpa [pq _ hv] using f _ vv)
  have wv := (mem_erase.mp (nbr_subset hw)).1
  have vw := (mem_filter.mp hw).1
  have cross : p v ⬝ᵥ q w = 0 := by
    have h := m.2 _ _ ⟨vv,mem_filter.mp hw⟩
    rwa [sigma,pq _ hv,dotProduct_zero,add_zero] at h
  obtain ⟨R,dq,dA,dv,dp,d,_⟩ := ruleAt hp v (q w) q 0
  obtain ⟨x,h⟩ := lift_small hp c.big vv (by omega)
    (derivative_delete (restrict_motion m v) dp d)
  let r := Function.update (Function.update dq v 0) v x
  have e (i) (iv : i ≠ v) : r i = dq i := by simp [r,iv]
  have pr : Pinned T r := by
    intro i hi
    rw [e _ (mem_erase.mp hi).1]
    exact Rule.vecEq (d i) (show R.vec 0 0 from fun _ => R.zero) (pq _ (ts hi))
  have cr : p b ⬝ᵥ r a = 0 := by
    rw [e _ av]
    simpa using Rule.eqZero (Rule.dot (dp _ bv) (d a)) aq
  obtain ⟨t,f⟩ := scale r h pr cr
  have z := Rule.eqZero (Rule.dot dv (d w)) cross
  rw [← e _ wv,f _ vw,dotProduct_smul,cross,smul_zero,zero_add] at z
  have qw := Four.dot_self_zero z
  have aw : a ≠ w := fun eq => act (eq.symm ▸ qw)
  have bw : b ≠ w := fun eq => (smul_ne_zero nz act) (ratio.symm.trans (eq.symm ▸ qw))
  apply c.replace_triangle hp vv (by omega) (mem_erase.mpr ⟨av,va⟩) (mem_erase.mpr ⟨bv,vb⟩)
    ne (D := insert w T) (by simp [show w ∉ T from fun h => wd (ts h),tc])
    (insert_subset (nbr_subset hw) (erase_subset_erase _ (Subset.trans ds c.sub)))
    (by simp [aw,at']) (by simp [bw,bt]) m nt _ nz ratio act
  intro i hi
  exact (mem_insert.mp hi).elim (fun h => h.symm ▸ qw) (fun k => pq _ (ts k))

theorem Minimal.inside (hp : AlgebraicGeneric p) (c : Minimal G V S p) (hv : v ∈ S) :
    4 ≤ (nbr G V v).card := by
  rcases c.bad with h|⟨a,ha,b,hb,ne,_,⟨ρ,nz,rat⟩,q,m,pq,act⟩
  · exact c.affine_degree hp h.1 hv
  by_cases va : v = a
  · subst v
    exact c.endpoint hp ha (by simp) ne m pq (by rw [rat _ m pq]; exact smul_ne_zero nz act)
      (fun r mr pr => (pinned_ab mr nz (rat _ mr pr)).2)
  by_cases vb : v = b
  · subst v
    exact c.endpoint hp hb (by simp) ne.symm m pq act
      (fun r mr pr => (pinned_ab mr nz (rat _ mr pr)).1)
  exact c.pinned_degree hp ha hb ne sdiff_subset (triple c.size ha hb ne) (by simp) (by simp)
    (mem_sdiff.mpr ⟨hv,by simp [va,vb]⟩) m pq act nz (rat _ m pq)

end Rigidity.E3.Bad
