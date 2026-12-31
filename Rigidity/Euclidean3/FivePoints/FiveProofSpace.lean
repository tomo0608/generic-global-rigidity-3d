module

public import Rigidity.Euclidean3.FivePoints.FiveProofCluster

@[expose] public section

/-! Dimension accounting with inactive labels. The dimension difference
automatically cancels their free coordinates. -/
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Rigidity.E3.FiveProof
variable {n : ℕ} {G : Graph n} {S V U : Finset (Fin n)} {p q r : Config n 4}
  {w : Fin n}

def motions (G : Graph n) (V : Finset (Fin n)) (p : Config n 4) :
    Submodule ℝ (Config n 4) where
  carrier := {q | Motion (restrict G V) p q}
  zero_mem' := ⟨fun _ => by simp,fun _ _ _ => by simp [sigma]⟩
  add_mem' := by
    intro q r a b
    change Motion _ _ q at a
    change Motion _ _ r at b
    refine ⟨fun i => by simp [dotProduct_add,a.1 i,b.1 i],?_⟩
    intro i j h
    have f := a.2 i j h
    have g := b.2 i j h
    simp only [sigma,Pi.add_apply,dotProduct_add] at f g ⊢
    linarith
  smul_mem' := by
    intro t q a
    change Motion _ _ q at a
    refine ⟨fun i => by simp [dotProduct_smul,a.1 i],?_⟩
    intro i j h
    simp only [sigma,Pi.smul_apply,dotProduct_smul,← smul_add]
    change t • sigma p q i j = 0
    rw [a.2 i j h,smul_zero]

def affineSpace (S : Finset (Fin n)) (p : Config n 4) : Submodule ℝ (Config n 4) where
  carrier := {q | AffineOn S p q}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro q r ⟨A,f⟩ ⟨B,g⟩
    exact ⟨A+B,fun i hi => by rw [Pi.add_apply,f _ hi,g _ hi,add_mulVec]⟩
  smul_mem' := by
    rintro t q ⟨A,f⟩
    exact ⟨t • A,fun i hi => by rw [Pi.smul_apply,f _ hi,smul_mulVec]⟩

def cliqueSpace (V : Finset (Fin n)) (p : Config n 4) := motions (graphOf (pairs V)) V p

lemma clique_iff (hp : AlgebraicGeneric p) (big : 4 ≤ V.card) :
    q ∈ cliqueSpace V p ↔ VertexMotion p q ∧ TrivialOn V p q := by
  constructor
  · intro m
    change Motion _ _ _ at m
    refine ⟨m.1,trivial_of_fixed hp big m.1 (fun i hi j hj ne => ?_)⟩
    apply m.2 i j
    refine ⟨hi,hj,(SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne,?_⟩⟩
    rcases lt_or_gt_of_ne ne with a|a
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,a⟩)
    exact .inr (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,a⟩)
  rintro ⟨k,A,sk,f⟩
  refine ⟨k,fun i j h => ?_⟩
  rw [sigma,f _ h.1,f _ h.2.1]
  exact skew_pair sk _ _

lemma motion_dim (hp : AlgebraicGeneric p) (G : Graph n) (V : Finset (Fin n)) :
    rank G V + finrank ℝ (motions G V p) = 3 * n := by
  obtain ⟨x,a,hx,nz,rfl⟩ := normalized_generic hp
  let L : Config n 3 →ₗ[ℝ] Config n 4 :=
    { toFun := fun u => liftVel x u a
      map_add' := by
        intro u v
        funext i j
        cases j using Fin.cases <;> simp [liftVel,dotProduct_add,mul_add]; ring
      map_smul' := by
        intro t u
        funext i j
        cases j using Fin.cases <;> simp [liftVel,dotProduct_smul] <;> ring }
  let K := LinearMap.ker (rowMap (restrict G V) 2 x)
  have inj : Function.Injective L := by
    intro u v h
    funext i j
    exact mul_left_cancel₀ (nz i) (show a i * u i j = a i * v i j from
      congrFun (congrFun h i) j.succ)
  have eq : motions G V (homogenize x a) = K.map L := by
    ext r
    constructor
    · intro m
      obtain ⟨u,f,e⟩ := motion_lift nz (G := G) (V := V) (p := x) (r := r) m
      exact ⟨u,mem_row_ker.mpr f,e.symm⟩
    rintro ⟨u,h,rfl⟩
    exact lift_motion a (mem_row_ker.mp h)
  rw [eq,← (K.equivMapOfInjective L inj).finrank_eq,rank_at_generic hx,rowRank]
  have t := (rowMap (restrict G V) 2 x).finrank_range_add_finrank_ker
  simpa [K,Point,Config,Module.finrank_pi,Module.finrank_pi_fintype,mul_comm] using t

lemma motion_excess (hp : AlgebraicGeneric p) (big : 5 ≤ V.card) (G : Graph n) :
    finrank ℝ (motions G V p) + rank G V + 6 = finrank ℝ (cliqueSpace V p) + 3 * V.card := by
  have l := motion_dim hp G V
  have h := motion_dim hp (graphOf (pairs V)) V
  have t : rank (graphOf (pairs V)) V = 3 * V.card - 6 :=
    clique_rank big (Subset.refl V) (by omega)
  unfold cliqueSpace
  omega

lemma rank_erase_lower (G : Graph n) (v : Fin n) (a : v ∈ V) :
    rank G V ≤ rank G (V.erase v) + (nbr G V v).card := by
  have sub : edges G (V.erase v) ⊆ edges G V := by
    rw [← star_complement]; exact sdiff_subset
  have z := (euclidean_matroid V).rank_step (show edges G V ⊆ pairs V from filter_subset _ _) sub
  rw [euclideanRank_edges,rank_inside (erase_subset _ _),← star_complement] at z
  have e : edges G V \ (edges G V \ starAt (edges G V) v) = starAt (edges G V) v := by
    ext i
    simp only [starAt,mem_sdiff,mem_filter]
    tauto
  rwa [e,star_card a] at z


lemma rank_remove (G : Graph n) (sub : U ⊆ V)
    (d : ∀ i ∈ U, (nbr G V i).card ≤ 5) :
    rank G V ≤ rank G (V \ U) + 5 * U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U out ih =>
    have hi := sub (mem_insert_self i U)
    have a := ih (Subset.trans (subset_insert i U) sub) (fun j hj => d j (mem_insert_of_mem hj))
    have b := rank_erase_lower G i (mem_sdiff.mpr ⟨hi,out⟩)
    have le : (nbr G (V \ U) i).card ≤ 5 :=
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (d i (mem_insert_self i U))
    rw [show V \ insert i U = (V \ U).erase i by
      ext; simp only [mem_sdiff,mem_insert,mem_erase]; tauto,card_insert_of_notMem out]
    omega

def domain (G : Graph n) (V S : Finset (Fin n)) (p : Config n 4) :=
  motions G V p ⊓ affineSpace S p

lemma domain_bound (hp : AlgebraicGeneric p) (big : 5 ≤ V.card)
    (m : Motion (restrict G V) p r) (no : ¬ AffineOn S p r) :
    finrank ℝ (domain G V S p) + rank G V + 7 ≤ finrank ℝ (cliqueSpace V p) + 3 * V.card := by
  have k : domain G V S p < motions G V p :=
    lt_of_le_of_ne inf_le_left (fun eq => no ((show r ∈ domain G V S p from eq.symm ▸
      (show r ∈ motions G V p from m)).2))
  have h := Submodule.finrank_lt_finrank_of_lt k
  have z := motion_excess hp big G
  omega

namespace Cluster
variable {L : Fin n → Config n 4 →ₗ[ℝ] Mat4} (c : Cluster G V S U p w L)
include c

lemma wmem : w ∈ V \ U := by
  obtain ⟨i,h⟩ := c.nonempty
  exact mem_sdiff.mpr ⟨((c.stars i h).adj).2.1,fun k => (mem_filter.mp (c.sub k)).2.ne rfl⟩

lemma oldsize : ((V \ U).erase w).card + 6 = V.card := by
  have vs : U ⊆ V := Subset.trans c.sub (filter_subset _ _)
  have k := card_sdiff_add_card_eq_card vs
  have p := card_pos.mpr (show (V \ U).Nonempty from ⟨_,c.wmem⟩)
  rw [card_erase_of_mem c.wmem]
  rw [c.size] at k
  omega

omit c in
lemma neighbours : nbr G (V \ U) w = nbr G V w \ U := by
  ext i
  simp only [nbr,mem_filter,mem_sdiff]
  tauto

lemma bottom (jt : Source.jt44) :
    finrank ℝ (domain G ((V \ U).erase w) S p) ≤
      finrank ℝ (cliqueSpace ((V \ U).erase w) p) + 9 := by
  obtain ⟨i,hi⟩ := c.nonempty
  have s := c.stars i hi
  have vs : U ⊆ V := Subset.trans c.sub (filter_subset _ _)
  have k := rank_remove G vs (fun j hj => (c.stars j hj).degreeFive.le)
  rw [c.size] at k
  have d := rank_erase_lower G _ c.wmem
  rw [neighbours,card_sdiff_of_subset c.sub,c.degree,c.size] at d
  have sub : (V \ U).erase w ⊆ V.erase i := by
    intro j hj
    obtain ⟨a,b⟩ := mem_sdiff.mp (mem_erase.mp hj).2
    exact mem_erase.mpr ⟨fun e => b (e.symm ▸ hi),a⟩
  obtain ⟨r,m,no⟩ := s.deleted s.hp s.hv s.out (H := G) (fun _ m => restrict_motion m _)
  have mr : Motion (restrict G ((V \ U).erase w)) p r :=
    ⟨m.1,fun a b e => m.2 a b ⟨sub e.1,sub e.2.1,e.2.2⟩⟩
  have z := c.oldsize
  have t := c.at_least_twelve jt
  have a := domain_bound s.hp (by omega : 5 ≤ ((V \ U).erase w).card) mr no
  have b := s.ind
  have e := s.count
  omega

end Cluster
end Rigidity.E3.FiveProof
