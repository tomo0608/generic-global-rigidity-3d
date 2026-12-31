module

public import Rigidity.Euclidean3.Stress.TwistOpen

@[expose] public section

/-! A nonempty open set of failures of global uniqueness for K₅,₅.
The density argument is made in the ambient space of all n labels. -/
noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Rigidity.E3
namespace Twist

def partner (z : Input) : Pair := (fun i => A z.2.1 (z.1.1 i),z.1.2)
def gap (p : Pair) := sq (p.1 0) (p.1 1)
def Fails (p : Pair) := ∃ q : Pair, gap p ≠ gap q ∧
  ∀ i j, sq (p.1 i) (p.2 j) = sq (q.1 i) (q.2 j)

lemma near : ∀ᶠ p in 𝓝 (F base).1, Fails p := by
  have c : Continuous gap := by
    unfold gap
    simp only [sq,measure_sq]
    fun_prop
  have d : Continuous partner :=
    ((contDiff_pi.mpr fun i => twist (ev contDiff_id.fst.fst i)).prodMk
      contDiff_id.fst.snd).continuous
  have diff : gap (F base).1 ≠ gap (partner base) := by
    norm_num [gap,partner,F,base,X,sq,measure_sq,Fin.sum_univ_succ]
  have k : {z | gap (F z).1 ≠ gap (partner z)} ∈ 𝓝 base :=
    (isOpen_ne_fun (c.comp smooth.continuous.fst) (c.comp d)).mem_nhds diff
  have m := image_mem_map (m := F) k
  rw [open_at_base] at m
  have t : Tendsto (fun p : Pair => (p,(0 : Point 5 × Point 5))) (𝓝 (F base).1)
      (𝓝 (F base)) := by
    conv_rhs => rw [← show ((F base).1,(0 : Point 5 × Point 5)) = F base by rw [← base_zero]]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t m] with p hp
  obtain ⟨z,hz,eq⟩ := hp
  have a : (F z).1 = p := congrArg Prod.fst eq
  have b : (F z).2 = 0 := congrArg Prod.snd eq
  rw [← a]
  exact ⟨partner z,hz,same z b⟩

variable {n : ℕ} {L R : Finset (Fin n)}

def sel (l : Fin 5 ≃ L) (r : Fin 5 ≃ R) (p : Config n 3) : Pair :=
  (fun i => p (l i), fun i => p (r i))

def put (l : Fin 5 ≃ L) (r : Fin 5 ≃ R) (p : Pair) : Config n 3 :=
  fun i => if h : i ∈ L then p.1 (l.symm ⟨i,h⟩)
    else if k : i ∈ R then p.2 (r.symm ⟨i,k⟩) else 0

lemma section_eq (l : Fin 5 ≃ L) (r : Fin 5 ≃ R) (dis : Disjoint L R) (p : Pair) :
    sel l r (put l r p) = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [sel,put,(l i).property]
  · have no : (r i).val ∉ L := fun h => disjoint_left.mp dis h (r i).property
    simp [sel,put,(r i).property,no]

lemma generic_failure (l : Fin 5 ≃ L) (r : Fin 5 ≃ R) (dis : Disjoint L R) :
    ∃ p : Config n 3, AlgebraicGeneric p ∧ Fails (sel l r p) := by
  have c : Continuous (sel l r) := by unfold sel; fun_prop
  have t := c.tendsto (put l r (F base).1)
  rw [section_eq l r dis] at t
  have m := mem_interior_iff_mem_nhds.mpr (show {p | Fails (sel l r p)} ∈
    𝓝 (put l r (F base).1) from t.eventually near)
  obtain ⟨p,hp,e⟩ := (Four.dense_algebraic n 3).exists_mem_open isOpen_interior ⟨_,m⟩
  exact ⟨p,hp,interior_subset (s := {p | Fails (sel l r p)}) e⟩

end Twist
open Twist

theorem k55 : Source.k55 := by
  rintro n G V ⟨size,L,⟨sub,bip⟩,sz⟩ hg
  let R := V \ L
  have rn : R.card = 5 := by rw [show R = V \ L from rfl,card_sdiff_of_subset sub,size,sz]
  let l := (equivFinOfCardEq sz).symm
  let r := (equivFinOfCardEq rn).symm
  have dis : Disjoint L R := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  obtain ⟨p,hp,q,ne,eq⟩ := generic_failure l r dis
  let w := put l r q
  have a : sel l r w = q := section_eq l r dis q
  rw [← a] at ne eq
  have edge (i j : Fin n) (hi : i ∈ L) (hj : j ∈ R) : sq (p i) (p j) = sq (w i) (w j) := by
    obtain ⟨s,es⟩ := l.surjective ⟨i,hi⟩
    obtain ⟨t,et⟩ := r.surjective ⟨j,hj⟩
    simpa [sel,es,et] using eq s t
  have he : Equivalent (restrict G V) 2 p w := by
    rintro i j ⟨hi,hj,hij⟩
    have m := (bip i hi j hj).mp hij
    by_cases e : i ∈ L
    · exact edge i j e (mem_sdiff.mpr ⟨hj,m.mp e⟩)
    have k := edge j i (by by_contra z; exact e (m.mpr z)) (mem_sdiff.mpr ⟨hi,e⟩)
    rwa [sq_symm,sq_symm (w j)] at k
  exact ne (hg p hp w he _ (sub (l 0).property) _ (sub (l 1).property))

end Rigidity.E3
