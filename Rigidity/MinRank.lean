module

public import Rigidity.Counting

@[expose] public section

open SimpleGraph Function Finset
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G H : Graph n} {p : ℝ} {x : Config n d}
attribute [local instance] compType
abbrev ec (G : Graph n) := Fintype.card (Edge G)
def incl (le : H ≤ G) : Edge H → Edge G := fun e => ⟨e.val,e.property.1,le e.property.2⟩
lemma incl_inj (le : H ≤ G) : Injective (incl le) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Edge G => z.val) h)
lemma ec_le (le : H ≤ G) : ec H ≤ ec G :=
  Fintype.card_le_of_injective _ (incl_inj le)
lemma ec_lt (le : H ≤ G) {a b} (hg : G.Adj a b) (hh : ¬ H.Adj a b) : ec H < ec G := by
  apply Fintype.card_lt_of_injective_not_surjective _ (incl_inj le)
  intro surj
  rcases lt_or_gt_of_ne hg.ne with lt|gt
  · obtain ⟨e,he⟩ := surj ⟨(a,b),lt,hg⟩
    have eq : e.val = (a,b) := congrArg Subtype.val he
    exact hh (by simpa [eq] using e.property.2)
  · obtain ⟨e,he⟩ := surj ⟨(b,a),gt,hg.symm⟩
    have eq : e.val = (b,a) := congrArg Subtype.val he
    exact hh (by simpa [eq] using e.property.2.symm)

lemma diff_card (le : H ≤ G) :
    Fintype.card {e : Edge G // ¬ H.Adj (src e) (dst e)} = ec G - ec H := by
  let E : Edge H ≃ {e : Edge G // H.Adj (src e) (dst e)} := {
    toFun := fun e => ⟨incl le e,e.property.2⟩
    invFun := fun e => ⟨e.val.val,e.val.property.1,e.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl,← Fintype.card_congr E]

lemma rank_extend (le : H ≤ G) :
    rowRank G p x ≤ rowRank H p x + (ec G - ec H) := by
  let A := LinearMap.range (rowMap G p x)
  let B := LinearMap.range (rowMap H p x)
  let T := {e : Edge G // ¬ H.Adj (src e) (dst e)}
  let L : A →ₗ[ℝ] B × (T → ℝ) := {
    toFun := fun a => (⟨fun e => a.val (incl le e),by
      obtain ⟨u,hu⟩ := a.property
      exact ⟨u,funext fun e => congrFun hu (incl le e)⟩⟩,fun e => a.val e.val)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Injective L := by
    intro a b eq
    apply Subtype.ext
    funext e
    by_cases h : H.Adj (src e) (dst e)
    · exact congrFun (congrArg (fun z : B × (T → ℝ) => z.1.val) eq)
        ⟨e.val,e.property.1,h⟩
    · exact congrFun (congrArg Prod.snd eq) ⟨e,h⟩
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,Module.finrank_pi,show Fintype.card T = _ from diff_card le] at h
  exact h

lemma component_bound (G : Graph n) (p : ℝ) (x : Config n d) :
    rowRank G p x ≤ (n - cc G) * d := by
  let K := LinearMap.ker (rowMap G p x)
  let L : (G.ConnectedComponent → Point d) →ₗ[ℝ] K := {
    toFun := fun u => ⟨fun i => u (G.connectedComponentMk i),by
      apply LinearMap.mem_ker.mpr
      funext e
      change rate (weights G p x) (fun i => u (G.connectedComponentMk i)) e = 0
      have eq : G.connectedComponentMk (src e) = G.connectedComponentMk (dst e) :=
        ConnectedComponent.sound e.property.2.reachable
      simp [rate,diff,eq]⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Injective L := by
    intro a b e
    funext c
    obtain ⟨i,rfl⟩ := component_surj G c
    exact congrFun (congrArg Subtype.val e) i
  have h := LinearMap.finrank_le_finrank_of_injective inj
  have r := (rowMap G p x).finrank_range_add_finrank_ker
  simp only [K,Config,Point,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h r
  unfold rowRank cc
  rw [Nat.sub_mul]
  omega

def Universal (p : ℝ) (x : Config n d) :=
  ∀ H : Graph n, Forests H d → IndependentAt H p x

lemma delete_count (e : Edge G) :
    ec (G.deleteEdges {s(src e,dst e)}) + 1 = ec G := by
  let D := G.deleteEdges {s(src e,dst e)}
  have sub : D ≤ G := deleteEdges_le _
  have eq : (fun f : Edge G => ¬ D.Adj (src f) (dst f)) = fun f => f = e := by
    funext f
    apply propext
    constructor
    · intro h
      by_contra ne
      exact h (deleteEdges_adj.mpr ⟨f.property.2,fun he => ne (edge_inj he)⟩)
    · rintro rfl h
      exact (deleteEdges_adj.mp h).2 rfl
  have one : 1 = ec G - ec D := by
    generalize D = H at sub eq ⊢
    have q : {f : Edge G // ¬ H.Adj (src f) (dst f)} ≃ {f : Edge G // f = e} :=
      Equiv.subtypeEquivRight (fun f => Iff.of_eq (congrFun eq f))
    simpa using (Fintype.card_congr q).symm.trans (diff_card sub)
  change ec D + 1 = _
  omega

lemma saturated (hx : Universal p x)
    (h : ∀ e : Edge G, rowRank G p x ≤ rowRank (G.deleteEdges {s(src e,dst e)}) p x)
    (u : Config n d) (hu : ∀ f, rate (weights G p x) u f = 0) (e : Edge G) :
    u (src e) = u (dst e) := by
  let D := G.deleteEdges {s(src e,dst e)}
  obtain ⟨B,le,sp,ind⟩ := basis_rows D p x
  let K := B ⊔ fromEdgeSet {s(src e,dst e)}
  have sub : K ≤ G := by
    apply sup_le (le.trans (deleteEdges_le _))
    intro i j hij
    have he : s(i,j) = s(src e,dst e) := (fromEdgeSet_adj _ |>.mp hij).1
    have a : s(i,j) ∈ G.edgeSet := by rw [he]; exact e.property.2
    exact a
  have ke : K.Adj (src e) (dst e) := Or.inr (fromEdgeSet_adj _ |>.mpr ⟨rfl,e.property.1.ne⟩)
  have lt : ec B < ec K := ec_lt le_sup_left ke (fun hb => (deleteEdges_adj.mp (le hb)).2 rfl)
  have back : K.deleteEdges {s(src e,dst e)} ≤ B := by
    intro a b hab
    obtain ⟨ha,hn⟩ := deleteEdges_adj.mp hab
    exact ha.elim id fun he => False.elim (hn (fromEdgeSet_adj _ |>.mp he).1)
  have ib := hx _ (sparse_iff_forests.mp ((necessary_forests ind).sparse.mono back))
  funext k
  by_contra ne
  let f : Edge K := ⟨e.val,e.property.1,ke⟩
  have fk := change_one (e := f) (k := k) ib (u := u)
    (fun a => hu (incl sub a)) (sub_ne_zero.mpr ne)
  have r := (rank_mono (p := p) (x := x) sub).trans ((h e).trans (rank_mono_spans sp))
  rw [rank_independent (hx _ fk),rank_independent ind] at r
  exact (not_le_of_gt lt) r

lemma component_lower (eq : ∀ u, (∀ e, rate (weights G p x) u e = 0) →
    ∀ e : Edge G, u (src e) = u (dst e)) :
    (n - cc G) * d ≤ rowRank G p x := by
  let K := LinearMap.ker (rowMap G p x)
  choose rep hr using component_surj G
  let L : K →ₗ[ℝ] (G.ConnectedComponent → Point d) := {
    toFun := fun u c => u.val (rep c)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have same (u : K) (i : Fin n) : u.val i = L u (G.connectedComponentMk i) := by
    have z := eq u.val (congrFun (LinearMap.mem_ker.mp u.property))
    funext k
    apply constant_of_reachable (f := fun j => u.val j k) (ConnectedComponent.exact (hr _).symm)
    intro a b hab
    rcases lt_or_gt_of_ne hab.ne with lt|gt
    · exact congrFun (z ⟨(a,b),lt,hab⟩) k
    · exact congrFun (z ⟨(b,a),gt,hab.symm⟩).symm k
  have inj : Injective L := by
    intro a b e
    apply Subtype.ext
    funext i
    rw [same a,same b,e]
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim := (rowMap G p x).finrank_range_add_finrank_ker
  simp only [K,Config,Point,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at bound dim
  unfold rowRank cc
  rw [Nat.sub_mul]
  omega

theorem rank_minimum (hx : Universal p x) (G : Graph n) :
    IsLeast {r : ℕ | ∃ T : Graph n, T ≤ G ∧ r = ec G - ec T + (n - cc T) * d}
      (rowRank G p x) := by
  constructor
  · by_cases h : ∀ e : Edge G, rowRank G p x ≤ rowRank (G.deleteEdges {s(src e,dst e)}) p x
    · refine ⟨G,le_rfl,?_⟩
      rw [Nat.sub_self,zero_add]
      exact le_antisymm (component_bound G p x) (component_lower (saturated hx h))
    push_neg at h
    obtain ⟨e,lt⟩ := h
    let D := G.deleteEdges {s(src e,dst e)}
    have sub : D ≤ G := deleteEdges_le _
    have c : ec D + 1 = ec G := delete_count e
    have r := rank_extend (x := x) (p := p) sub
    obtain ⟨T,le,eq⟩ := (rank_minimum hx D).1
    refine ⟨T,le.trans sub,?_⟩
    have b := ec_le le
    change rowRank D p x < _ at lt
    omega
  · rintro r ⟨T,le,rfl⟩
    rw [add_comm]
    exact (rank_extend le).trans (Nat.add_le_add_right (component_bound T p x) _)
termination_by ec G
decreasing_by exact Nat.lt_of_succ_le (delete_count e).le

theorem generic_rank_minimum (G : Graph n) (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) (hx : PGeneric p x) :
    IsLeast {r : ℕ | ∃ T : Graph n, T ≤ G ∧ r = ec G - ec T + (n - cc T) * d}
      (rowRank G p x) :=
  rank_minimum (fun _ => (generic_independent_nonint hp hs hx).mpr) G

end Rigidity
