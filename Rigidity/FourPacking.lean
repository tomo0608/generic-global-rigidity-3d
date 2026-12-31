module

public import Rigidity.Nonintegral

@[expose] public section

noncomputable section
open Function Matrix Finset SimpleGraph
open scoped Classical

namespace Rigidity.Four
variable {n d : ℕ} {G : Graph n} {x : Config n d} {p : ℝ}

/-- Full column rank modulo translations, for arbitrary row coefficients. -/
def Rigid (g : Slot G d → ℝ) : Prop :=
  ∀ u, (∀ e, rate g u e = 0) → ∀ a b, u a = u b

def singleRow (g : Slot G d → ℝ) (e : Edge G) (k : Fin d) (i : Slot G d) : ℝ :=
  if i.1 = e then (if i.2 = k then 1 else 0) else g i

lemma singleRow_rate (g : Slot G d → ℝ) (e : Edge G) (k : Fin d)
    (u : Config n d) (f : Edge G) :
    rate (singleRow g e k) u f =
      if f = e then diff u (f,k) else rate g u f := by
  by_cases eq : f = e
  · subst f
    simp [rate, singleRow, ite_mul]
  · simp [rate, singleRow, eq]

/-- One row can be replaced by a single coordinate without losing rigidity. -/
theorem rigid_replace [NeZero d] {g : Slot G d → ℝ} (h : Rigid g)
    (e : Edge G) : ∃ k : Fin d, Rigid (singleRow g e k) := by
  by_contra! bad
  have fail (k : Fin d) : ∃ u : Config n d,
      (∀ f, f ≠ e → rate g u f = 0) ∧ diff u (e,k) = 0 ∧ rate g u e ≠ 0 := by
    have hf := bad k
    unfold Rigid at hf
    push_neg at hf
    obtain ⟨u, hu, a, b, hn⟩ := hf
    simp only [singleRow_rate] at hu
    have off : ∀ f, f ≠ e → rate g u f = 0 := fun f ne => by simpa [ne] using hu f
    refine ⟨u,off,by simpa using hu e,fun he => hn (h u ?_ a b)⟩
    intro f
    by_cases hfe : f = e
    · exact hfe.symm ▸ he
    · exact off f hfe
  obtain ⟨v, hv, _, nv⟩ := fail 0
  apply nv
  apply sum_eq_zero
  intro k _
  obtain ⟨u,hu,du,nu⟩ := fail k
  let w : Config n d := fun i l => rate g u e * v i l - rate g v e * u i l
  have hw (f : Edge G) : rate g w f = 0 := by
    have eq : rate g w f = rate g u e * rate g v f - rate g v e * rate g u f := by
      conv_rhs => simp only [rate, Finset.mul_sum, ← Finset.sum_sub_distrib]
      unfold rate w
      apply sum_congr rfl
      intro j _
      simp only [diff,rate]
      ring
    rw [eq]
    by_cases fe : f = e
    · subst f; ring
    · rw [hv f fe, hu f fe]; ring
  have same := congrFun (h w hw (src e) (dst e)) k
  have zero : rate g u e * diff v (e,k) = 0 := by
    dsimp [w] at same
    simp only [diff] at du ⊢
    linear_combination same + rate g v e * du
  rw [(mul_eq_zero.mp zero).resolve_left nu, mul_zero]

theorem rigid_axis [NeZero d] {g : Slot G d → ℝ} (h : Rigid g)
    (S : Finset (Edge G)) : ∃ g' : Slot G d → ℝ, Rigid g' ∧
      ∀ e ∈ S, ∃ k : Fin d, ∀ l, g' (e,l) = if l = k then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨g,h,by simp⟩
  | @insert e S ne ih =>
    obtain ⟨g',hg,axis⟩ := ih
    obtain ⟨k,hk⟩ := rigid_replace hg e
    refine ⟨_,hk,?_⟩
    intro f hf
    rcases mem_insert.mp hf with rfl | hm
    · exact ⟨k,fun l => by simp [singleRow]⟩
    · have fe : f ≠ e := fun he => ne (he ▸ hm)
      obtain ⟨j,hj⟩ := axis f hm
      exact ⟨j,fun l => by simp [singleRow,fe,hj]⟩

theorem rigid_packs [NeZero n] [NeZero d] {g : Slot G d → ℝ} (h : Rigid g) :
    Packs G d := by
  obtain ⟨q,hq,ha⟩ := rigid_axis h univ
  choose c hc using fun e => ha e (mem_univ e)
  have conn (k : Fin d) : (piece c k).Connected := by
    constructor
    intro a b
    let u : Config n d := fun i j =>
      if j = k ∧ (piece c k).Reachable a i then 1 else 0
    have hu (e : Edge G) : rate q u e = 0 := by
      simp only [rate,hc,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,diff]
      by_cases eq : c e = k
      · have edge : (piece c k).Adj (src e) (dst e) := ⟨e,eq,rfl⟩
        have iff : (piece c k).Reachable a (src e) ↔ (piece c k).Reachable a (dst e) :=
          ⟨fun v => v.trans edge.reachable, fun v => v.trans edge.symm.reachable⟩
        simp [u,eq,iff]
      · simp [u,eq]
    by_contra no
    have he := congrFun (hq u hu a b) k
    simp [u, Reachable.refl,no] at he
  choose T sub tree using fun k => (conn k).exists_isTree_le
  refine ⟨T,fun i => ⟨?_,tree i⟩,?_⟩
  · intro a b e
    obtain ⟨f,_,ef⟩ := sub i e
    have adj : G.Adj (src f) (dst f) := f.property.2
    rcases Sym2.eq_iff.mp ef with eq|eq
    · rwa [← eq.1, ← eq.2]
    · rw [← eq.1, ← eq.2]; exact adj.symm
  · intro i j ne a b h1 h2
    obtain ⟨e,hi,ei⟩ := sub i h1
    obtain ⟨f,hj,fj⟩ := sub j h2
    exact ne (hi.symm.trans ((congrArg c (edge_inj (ei.trans fj.symm))).trans hj))

theorem infRigid_packs [NeZero n] [NeZero d] (h : InfRigid G p x) :
    Packs G d := rigid_packs (g := weights G p x) h

end Rigidity.Four
