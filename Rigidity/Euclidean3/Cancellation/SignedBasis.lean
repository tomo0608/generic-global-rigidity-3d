import Rigidity.Euclidean3.Cancellation.SignedRows
import Rigidity.Euclidean3.LocalRigidity.CircuitPick
import Rigidity.Euclidean3.Stress.Hendrickson
noncomputable section
open Finset Matrix
open scoped Classical
namespace Rigidity.E3.Signed
variable {n : ℕ} {G : Graph n} {V W U : Finset (Fin n)} {p : Config n 3}
  {M : StressMatrix n} {ι : Type} [Fintype ι]


open GHT
variable {B : Pairs n}

structure Basis (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) : Prop where
  sub : B ⊆ edges G V
  ind : euclideanRank V B = B.card
  full : B.card = rank G V

theorem exists_basis (G : Graph n) (V : Finset (Fin n)) : ∃ B, Basis G V B := by
  obtain ⟨B,s,i,h⟩ := (euclidean_matroid V).basis (show edges G V ⊆ pairs V from filter_subset _ _)
  rw [euclideanRank_edges] at h
  exact ⟨B,s,i,h⟩

abbrev Extra (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) := ↥(edges G V \ B)

/-- The stress coefficient of an edge is the negative off-diagonal entry. -/
def Normal (G : Graph n) (V : Finset (Fin n)) (B : Pairs n) (p : Config n 3)
    (D : Extra G V B → StressMatrix n) :=
  ∀ e, Stress G V p (D e) ∧ ∀ f : Extra G V B, -D e f.val.1 f.val.2 = if f = e then 1 else 0

lemma smaller {F : Pairs n} (sub : F ⊆ edges G V)
    (s : Stress (graphOf F) V p M) : Stress G V p M := by
  refine ⟨s.symm,?_,s.constant,s.coordinate⟩
  intro i j nz
  obtain ⟨a,b,d⟩ := s.support _ _ nz
  refine ⟨a,b,d.imp_right fun k => ?_⟩
  rcases (SimpleGraph.fromRel_adj _ _ _).mp k with ⟨_,h|h⟩
  · exact (mem_filter.mp (sub h)).2
  exact (mem_filter.mp (sub h)).2.symm

lemma annul {H : Graph n} {L : Data H V →ₗ[ℝ] ℝ}
    (zero : ∀ r ∈ LinearMap.range (rowMap (restrict H V) 2 p), L r = 0) :
    Stress H V p (edgeForm L) := by
  have a := edgeForm_stress L
  refine ⟨a.symm,a.support,a.constant,?_⟩
  intro k
  funext i
  rw [edgeForm_mul]
  apply zero
  let u : Config n 3 := fun j => Pi.single k ((Pi.single i 1 : Fin n → ℝ) j)
  refine ⟨u,funext fun e => ?_⟩
  rw [eval_row,vel,dotProduct_sub]
  simp [product,u,dotProduct_single,src,dst]
  ring

lemma normal_exists (hp : AlgebraicGeneric p) (b : Basis G V B) :
    ∃ D, Normal G V B p D := by
  suffices h : ∀ e : Extra G V B, ∃ N, Stress G V p N ∧
      ∀ f : Extra G V B, -N f.val.1 f.val.2 = if f = e then 1 else 0 by
    choose D s using h
    exact ⟨D,s⟩
  intro e
  obtain ⟨mem,out⟩ := mem_sdiff.mp e.property
  let F := insert e.val B
  let H := graphOf F
  have sub : F ⊆ edges G V := insert_subset mem b.sub
  have fs : F ⊆ pairs V := Subset.trans sub (filter_subset _ _)
  have bs : B ⊆ F := subset_insert _ _
  have lt := (mem_filter.mp (mem_filter.mp mem).1).2
  let x := -product H V (Pi.single e.val.1 1) (Pi.single e.val.2 1)
  have outx : x ∉ LinearMap.range (rowMap (restrict H V) 2 p) := by
    rintro ⟨u,eq⟩
    have val (a) (ha : a ∈ F) : vel p u a.1 a.2 = x (asEdge fs ⟨a,ha⟩) :=
      (eval_row (asEdge fs ⟨a,ha⟩) p u).symm.trans (congrFun eq _)
    have z : u ∈ flex V p B := by
      apply (mem_flex (Subset.trans bs fs)).mpr
      intro a ha
      rw [val a (bs ha)]
      have l := (mem_filter.mp (fs (bs ha))).2
      have ne : a ≠ e.val := fun h => out (h ▸ ha)
      change -(((Pi.single e.val.1 1 : Fin n → ℝ) a.1 - (Pi.single e.val.1 1 : Fin n → ℝ) a.2) *
        ((Pi.single e.val.2 1 : Fin n → ℝ) a.1 - (Pi.single e.val.2 1 : Fin n → ℝ) a.2)) = 0
      simp only [Pi.single_apply]
      split_ifs <;> first | norm_num; done | exact (ne (Prod.ext (by omega) (by omega))).elim
    have nz : u ∉ flex V p F := by
      intro k
      have m : e.val ∈ F := mem_insert_self _ _
      have r := ((mem_flex fs).mp k _ m).symm.trans (val _ m)
      simp [x,product,src,dst,asEdge,Pi.single_apply,lt.ne,lt.ne.symm] at r
    have l := (rank_strict hp bs fs z nz).trans_le (rank_inc sub (filter_subset _ _))
    rw [b.ind,b.full,euclideanRank_edges] at l
    exact lt_irrefl _ l
  obtain ⟨L,one,zero⟩ := Star.separator outx
  have s := annul zero
  refine ⟨_,smaller sub s,fun f => ?_⟩
  by_cases h : f = e
  · subst f
    rw [if_pos rfl]
    exact (map_neg L _).symm.trans one
  rw [if_neg h,neg_eq_zero]
  apply by_contra
  intro nz
  have m := (mem_sdiff.mp f.property).1
  have l := (mem_filter.mp (mem_filter.mp m).1).2
  obtain ⟨a,d,ad⟩ := s.support _ _ nz
  have inc := pair_edge a d (ad.resolve_left l.ne)
  rw [Flat.graph_edges fs,pairOf,min_eq_left l.le,max_eq_right l.le,Prod.mk.eta] at inc
  exact (mem_sdiff.mp f.property).2 ((mem_insert.mp inc).resolve_left (fun t => h (Subtype.ext t)))

end Rigidity.E3.Signed
