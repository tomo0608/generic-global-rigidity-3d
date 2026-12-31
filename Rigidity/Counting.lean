module

public import Rigidity.FiniteExtrema
public import Rigidity.Simultaneous

@[expose] public section

open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Rigidity
variable {n d : ℕ} {G : Graph n} {p : ℝ} {x : Config n d}

def Sparse (G : Graph n) (d : ℕ) :=
  ∀ S : Finset (Fin n), S.Nonempty → (Four.inside G S).card ≤ (S.card - 1) * d

lemma Forests.sparse (h : Forests G d) : Sparse G d := by
  obtain ⟨g,hg⟩ := forest_formal h
  exact fun _ hs => Four.sparse hg hs

lemma Sparse.mono {H : Graph n} (h : Sparse G d) (le : H ≤ G) : Sparse H d := by
  intro S hs
  apply le_trans _ (h S hs)
  let f : Edge H → Edge G := fun e => ⟨e.val,e.property.1,le e.property.2⟩
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    have t := Four.in_inside.mp ha
    exact Four.in_inside.mpr t
  · intro a _ b _ eq
    exact Subtype.ext (congrArg (fun z : Edge G => z.val) eq)

lemma component_surj (G : Graph n) : Surjective G.connectedComponentMk := by
  intro c
  induction c using ConnectedComponent.ind with
  | h i => exact ⟨i,rfl⟩

local instance compType (G : Graph n) : Fintype G.ConnectedComponent := Fintype.ofSurjective _ (component_surj G)
abbrev cc (G : Graph n) := Fintype.card G.ConnectedComponent

lemma sparse_total (h : Sparse G d) :
    Fintype.card (Edge G) + cc G * d ≤ n * d := by
  let v := G.connectedComponentMk
  let e := fun a : Edge G => v (src a)
  have count (c : G.ConnectedComponent) :
      (univ.filter fun a => e a = c).card + d ≤ (univ.filter fun i => v i = c).card * d := by
    let S := univ.filter fun i => v i = c
    obtain ⟨i,hi⟩ := component_surj G c
    have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have sub : (univ.filter fun a => e a = c) ⊆ Four.inside G S := by
      intro a ha
      have eq : v (src a) = c := (mem_filter.mp ha).2
      have same : v (src a) = v (dst a) := ConnectedComponent.sound a.property.2.reachable
      exact Four.in_inside.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,
        mem_filter.mpr ⟨mem_univ _,same.symm.trans eq⟩⟩
    have b := (card_le_card sub).trans (h S ne)
    have z : (S.card - 1) * d + d = S.card * d := by
      rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (card_pos.mpr ne))]
    exact (Nat.add_le_add_right b d).trans z.le
  have b := sum_le_sum (s := univ) (fun c _ => count c)
  have cnt {α : Type} [Fintype α] (f : α → G.ConnectedComponent) :
      ∑ c, (univ.filter fun a => f a = c).card = Fintype.card α := by
    simpa using sum_fiberwise univ f (fun _ => (1:ℕ))
  rw [sum_add_distrib,cnt,← sum_mul,cnt] at b
  simpa [cc] using b

lemma full_of_constant (h : Sparse G d)
    (eq : ∀ u, (∀ e, rate (weights G p x) u e = 0) → ∀ e : Edge G, u (src e) = u (dst e)) :
    IndependentAt G p x := by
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
  have le := (LinearMap.range (rowMap G p x)).finrank_le
  have tot := sparse_total h
  change Module.finrank ℝ (LinearMap.range (rowMap G p x)) + Module.finrank ℝ K =
    Module.finrank ℝ (Config n d) at dim
  simp only [Config,Point,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,mul_one,cc] at bound dim le tot
  apply fullRows_iff_surjective.mpr
  change Surjective (rowMap G p x)
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  omega

lemma change_one {e : Edge G} {k : Fin d}
    (hd : IndependentAt (G.deleteEdges {s(src e,dst e)}) p x)
    {u : Config n d} (hu : ∀ f, rate (weights G p x) u f = 0) (nz : diff u (e,k) ≠ 0) :
    Forests G d := by
  apply necessary_forests (g := Four.singleRow (weights G p x) e k)
  apply fullRows_iff_surjective.mpr
  intro b
  let D := G.deleteEdges {s(src e,dst e)}
  let inc : Edge D → Edge G := fun a => ⟨a.val,a.property.1,(deleteEdges_adj.mp a.property.2).1⟩
  obtain ⟨v,hv⟩ := fullRows_iff_surjective.mp hd (fun a => b (inc a))
  let t := (b e - diff v (e,k)) / diff u (e,k)
  refine ⟨v + t • u,?_⟩
  funext f
  rw [Four.singleRow_rate]
  split_ifs with he
  · subst f
    have a : diff (v + t • u) (e,k) = diff v (e,k) + t * diff u (e,k) := by
      simp only [diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [a,show t * diff u (e,k) = _ from div_mul_cancel₀ (b e - diff v (e,k)) nz]
    ring
  · let a : Edge D := ⟨f.val,f.property.1,deleteEdges_adj.mpr ⟨f.property.2,
      fun hh => he (edge_inj hh)⟩⟩
    have h : rowMap G p x v f = b f := congrFun hv a
    change rowMap G p x (v + t • u) f = _
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,h,show rowMap G p x u f = 0 from hu f,smul_zero,add_zero]

theorem sparse_iff_forests : Sparse G d ↔ Forests G d := by
  refine ⟨fun h => ?_,Forests.sparse⟩
  by_contra bad
  let S := {H : Graph n | H ≤ G ∧ ¬ Forests H d}
  obtain ⟨H,⟨le,no⟩,minimal⟩ := Rigidity.minimal_in S
    (Set.toFinite _) ⟨G,le_rfl,bad⟩
  have nonint : ∀ z : ℤ, (3/2:ℝ) ≠ z := by
    intro z hz
    have a : (1:ℤ) < z := by exact_mod_cast (show (1:ℝ) < z by linarith)
    have b : z < (2:ℤ) := by exact_mod_cast (show (z:ℝ) < 2 by linarith)
    omega
  obtain ⟨U,_,dense,good⟩ := simultaneous_noninteger n d (by norm_num) nonint
  obtain ⟨x,hx⟩ := dense.nonempty
  apply no
  apply necessary_forests
  apply full_of_constant (p := 3/2) (x := x) (h.mono le)
  intro u hu e
  let D := H.deleteEdges {s(src e,dst e)}
  have sub : D ≤ H := deleteEdges_le _
  have hd : Forests D d := by
    by_contra fail
    have eq : H = D := minimal D ⟨sub.trans le,fail⟩ sub
    have he : H.Adj (src e) (dst e) := e.property.2
    have hd' : D.Adj (src e) (dst e) := eq ▸ he
    exact (deleteEdges_adj.mp hd').2 rfl
  funext k
  by_contra ne
  exact no (change_one (e := e) (k := k) ((good x hx D).2.1.mpr hd) hu (sub_ne_zero.mpr ne))

theorem simultaneous_sparse (n d : ℕ) {p : ℝ} (hp : 1 < p)
    (hs : ∀ z : ℤ, p ≠ (z : ℝ)) :
    ∃ U : Set (Config n d), IsOpen U ∧ Dense U ∧
      ∀ x ∈ U, ∀ G : Graph n, MaxRank G p x ∧ (IndependentAt G p x ↔ Sparse G d) := by
  obtain ⟨U,ho,hd,h⟩ := simultaneous_noninteger n d hp hs
  exact ⟨U,ho,hd,fun x hx G => ⟨(h x hx G).1,(h x hx G).2.1.trans sparse_iff_forests.symm⟩⟩
end Rigidity
